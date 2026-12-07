# SPDX-License-Identifier: MIT
# Copyright (c) 2026 thriller1982
# Run in PowerShell 7 with Lean 4.35.0-rc2 on PATH.
# Use -Clean to also remove this run's private cache after completion.
[CmdletBinding()]
param([switch]$Clean)
$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$modules = @('StatementModel','SpiderFinite','SpiderGraph','SpiderPacking','SpiderExchange','SpiderCandidates','SpiderBlocks','SpiderLocal','SpiderFinish','SpiderGreedy','SpiderPayment','SpiderCritical','SpiderFour','SpiderTheorem','SpiderControls','CubeBits','CubeGraph','CubeDegree','CubeColor','CubeExtremal','CubeControls')
$audits = @('SpiderAuditRun','CubeAuditRun')
$allowed = @('propext','Classical.choice','Quot.sound')
foreach ($dir in 'Lean','Audit') {
    $expected=if($dir -eq 'Lean'){$modules}else{$audits}
    $actual=@(Get-ChildItem -LiteralPath (Join-Path $root $dir) -File -Filter '*.lean' | ForEach-Object BaseName)
    if(Compare-Object @($expected | Sort-Object) @($actual | Sort-Object)){throw "Unexpected modules in $dir"}
}
$model = Get-Content -LiteralPath (Join-Path $root 'Lean/StatementModel.lean') -Raw
$challenge = Get-Content -LiteralPath (Join-Path $root 'Challenge.lean') -Raw
if (!$challenge.StartsWith($model, [StringComparison]::Ordinal)) {
    throw 'The Challenge model differs from Lean/StatementModel.lean'
}
$seen=@()
foreach ($m in ($modules+$audits)) {
    $dir=if($m -in $audits){'Audit'}else{'Lean'}
    $path=Join-Path $root "$dir/$m.lean"
    $source=Get-Content -LiteralPath $path -Raw
    if ($source -cmatch '\b(sorry|admit|native_decide|unsafe|partial|sorryAx)\b|(?m)^\s*(private\s+|protected\s+)?axiom\b') {throw "Disallowed token in $m"}
    if ($source -cmatch '(?m)^\s*prelude\b') {throw "Unexpected prelude in $m"}
    foreach ($line in ($source -split '\r?\n' | Where-Object {$_ -cmatch '^\s*(?:public\s+)?import\s'})) {
        foreach ($dep in (($line.Trim() -replace '^(?:public\s+)?import\s+','') -split '\s+')) {
            if ($dep -cne 'Init' -and $dep -cnotin $seen) {throw "Unexpected import $dep in $m"}
        }
    }
    if ($dir -eq 'Lean') {$seen+= $m}
}
$baseline=Join-Path $root 'LEAN-BASELINE-SHA256.txt'
$covered=@()
foreach($line in (Get-Content -LiteralPath $baseline)){
    if($line -cnotmatch '^([0-9A-Fa-f]{64})  ((?:Lean|Audit)/[A-Za-z0-9]+\.lean)$'){throw "Malformed Lean baseline row"}
    $hash,$rel=$Matches[1],$Matches[2]
    $covered+=$rel
    if((Get-FileHash -LiteralPath (Join-Path $root $rel) -Algorithm SHA256).Hash -ne $hash){throw "Lean baseline mismatch for $rel"}
}
$all=@($modules | ForEach-Object {"Lean/$_.lean"})+@($audits | ForEach-Object {"Audit/$_.lean"})
if(Compare-Object @($all | Sort-Object) @($covered | Sort-Object)){throw 'Lean baseline coverage mismatch'}
$lean=(Get-Command lean -CommandType Application -ErrorAction Stop).Source
$baseCache=Join-Path $root ('.lean-audit-' + [Guid]::NewGuid().ToString('N'))
$moduleDir=Join-Path $root 'Lean'
$auditDir=Join-Path $root 'Audit'
$previous=$env:LEAN_PATH
$previousSrc=$env:LEAN_SRC_PATH
$proofCount=0
$null=New-Item -ItemType Directory -Path $baseCache
Push-Location -LiteralPath $baseCache
try {
    $env:LEAN_PATH=$baseCache
    $env:LEAN_SRC_PATH=$null
    $flags=@('--trust=0','-j1','-M768')
    $version=& $lean @flags --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.35\.0-rc2(?:,|\s)' ) {throw "Expected Lean 4.35.0-rc2, got $version"}
    Write-Output $version
    foreach ($m in $modules) {
        & $lean @flags "--root=$moduleDir" -o (Join-Path $baseCache "$m.olean") (Join-Path $moduleDir "$m.lean")
        if ($LASTEXITCODE -ne 0) {throw "Lean exited $LASTEXITCODE for $m"}
        Write-Output "$m exit 0"
    }
    foreach ($a in $audits) {
        $path=Join-Path $auditDir "$a.lean"
        $expected=@(Get-Content -LiteralPath $path | ForEach-Object {if($_ -cmatch '^#print axioms ([A-Za-z0-9_.]+)$'){$Matches[1]}})
        $actual=@()
        $out=& $lean @flags "--root=$auditDir" $path
        if ($LASTEXITCODE -ne 0) {throw "Lean exited $LASTEXITCODE for $a"}
        foreach ($line in $out) {
            if ($line -cmatch "^'([^']+)' depends on axioms: \[(.*)\]$") {
                $actual+=$Matches[1]
                foreach ($ax in ($Matches[2] -split ', ')){if($ax -cnotin $allowed){throw "Unexpected axiom $ax"}}
            } elseif ($line -cmatch "^'([^']+)' does not depend on any axioms$") {
                $actual+=$Matches[1]
            }
            Write-Output $line
        }
        if (Compare-Object @($expected | Sort-Object) @($actual | Sort-Object)) {throw "Axiom audit coverage mismatch for $a"}
        $proofCount+=$actual.Count
        Write-Output "$a exit 0"
    }
    Write-Output "PASS: $($modules.Count) compiled modules, $($audits.Count) audit files, $proofCount checked axiom reports."
} finally {
    Pop-Location
    $env:LEAN_PATH=$previous
    $env:LEAN_SRC_PATH=$previousSrc
    if($Clean){
        $resolved=Get-Item -LiteralPath $baseCache
        if($resolved.Parent.FullName -ne $root -or $resolved.Name -notmatch '^\.lean-audit-[0-9a-f]{32}$' -or ($resolved.Attributes -band [IO.FileAttributes]::ReparsePoint)){
            throw 'Unexpected cache directory; leaving it untouched'
        }
        Remove-Item -LiteralPath $resolved.FullName -Recurse -Force
    }
}
