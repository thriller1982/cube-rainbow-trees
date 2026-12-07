# SPDX-License-Identifier: MIT
# Copyright (c) 2026 thriller1982
param(
    [ValidatePattern('^build-[A-Za-z0-9][A-Za-z0-9-]*$')]
    [string] $RunName = 'build-recheck'
)

$ErrorActionPreference = 'Stop'
$root = $PSScriptRoot
$run = Join-Path $root $RunName
if (Test-Path -LiteralPath $run) { throw "Build directory already exists: $RunName" }
$engine = (Get-Command xelatex.exe -ErrorAction Stop).Source
$install = Split-Path (Split-Path (Split-Path (Split-Path $engine)))
if (!(Test-Path -LiteralPath (Join-Path $install 'miktex\config'))) {
    throw 'This script expects an installed MiKTeX XeLaTeX.'
}

$null = New-Item -ItemType Directory -Path $run
$config = (New-Item -ItemType Directory -Path (Join-Path $run 'config')).FullName
$data = (New-Item -ItemType Directory -Path (Join-Path $run 'data')).FullName
$temporary = (New-Item -ItemType Directory -Path (Join-Path $run 'temp')).FullName
$startup = Join-Path $run 'miktexstartup.ini'
@"
[Auto]
Config=Portable
[Paths]
UserConfig=$config
UserData=$data
UserInstall=$install
[Core]
NoRegistry=true
"@ | Set-Content -LiteralPath $startup -Encoding utf8NoBOM

# Scope all writable TeX locations to this run. The installed tree supplies packages.
$settings = @{
    MIKTEX_USERCONFIG = $config
    MIKTEX_USERDATA = $data
    MIKTEX_USERINSTALL = $install
    MIKTEX_USERSTARTUPFILE = $startup
    MIKTEX_COMMONSTARTUPFILE = $startup
    MIKTEX_CORE_NOREGISTRY = 'true'
    TEMP = $temporary
    TMP = $temporary
    OMP_NUM_THREADS = '1'
}
$previous = @{}
foreach ($key in $settings.Keys) {
    $previous[$key] = [Environment]::GetEnvironmentVariable($key, 'Process')
    [Environment]::SetEnvironmentVariable($key, $settings[$key], 'Process')
}

Push-Location -LiteralPath $run
try {
    & $engine --version *> 'engine.txt'
    if ($LASTEXITCODE -ne 0) { throw "XeLaTeX version check failed (exit $LASTEXITCODE)." }

    foreach ($lang in @('en','zh')) {
        $base = "paper-$lang"
        Copy-Item -LiteralPath (Join-Path $root "$base.tex") -Destination .
        for ($pass = 1; $pass -le 2; $pass++) {
            & $engine --disable-installer --disable-write18 --halt-on-error --interaction=nonstopmode --recorder "$base.tex" *> "$base-pass-$pass.txt"
            if ($LASTEXITCODE -ne 0) { throw "$base pass $pass failed (exit $LASTEXITCODE)." }
            Write-Output "$base pass $pass exit 0"
        }
        if (!(Test-Path -LiteralPath "$base.pdf" -PathType Leaf)) { throw "$base.pdf missing." }
    }
} finally {
    Pop-Location
    foreach ($key in $settings.Keys) {
        [Environment]::SetEnvironmentVariable($key, $previous[$key], 'Process')
    }
}
