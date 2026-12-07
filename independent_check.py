# SPDX-License-Identifier: MIT
# Copyright (c) 2026 thriller1982
"""Bounded independent search: behavior checks, not a proof."""
import os
import random

def limit():
    if os.name != "nt":
        import resource
        resource.setrlimit(resource.RLIMIT_AS, (256 << 20, 256 << 20))
        return
    import ctypes as c
    from ctypes import wintypes as w
    class Basics(c.Structure):
        _fields_ = [('p', c.c_longlong), ('j', c.c_longlong),
                    ('flags', w.DWORD), ('min', c.c_size_t), ('max', c.c_size_t),
                    ('active', w.DWORD), ('aff', c.c_size_t),
                    ('priority', w.DWORD), ('sched', w.DWORD)]
    class Ext(c.Structure):
        _fields_ = [('basic', Basics), ('io', c.c_ulonglong * 6),
                    ('proc', c.c_size_t), ('job', c.c_size_t),
                    ('peak_proc', c.c_size_t), ('peak_job', c.c_size_t)]
    k = c.WinDLL('kernel32', use_last_error=True)
    k.CreateJobObjectW.restype = k.GetCurrentProcess.restype = w.HANDLE
    k.SetInformationJobObject.argtypes = [w.HANDLE, c.c_int, c.c_void_p, w.DWORD]
    k.AssignProcessToJobObject.argtypes = [w.HANDLE, w.HANDLE]
    job = k.CreateJobObjectW(None, None)
    x = Ext()
    x.basic.flags = 0x100
    x.proc = 256 << 20
    if not job or not k.SetInformationJobObject(job, 9, c.byref(x), c.sizeof(x)) or not k.AssignProcessToJobObject(job, k.GetCurrentProcess()):
        raise c.WinError(c.get_last_error())

def cube(n, directions):
    return [(v, v ^ (1 << i), i) for v in range(1 << n)
            for i in range(directions) if not v & (1 << i)]

def adj(vertices, edges):
    g = {x: {} for x in vertices}
    for x, y, color in edges:
        assert x != y and y not in g[x]
        assert color not in g[x].values() and color not in g[y].values()
        g[x][y] = g[y][x] = color
    return g

def occurs(g, r, a):
    """Explicit injective mapping of the tree, in parent-before-child order."""
    parents = [p for i in range(r) for p in (0, 2 * i + 1)] + [0] * a
    if len({c for row in g.values() for c in row.values()}) < len(parents):
        return False
    def visit(images, vertices, colors):
        i = len(images) - 1
        if i == len(parents):
            return True
        for y, c in g[images[parents[i]]].items():
            if y not in vertices and c not in colors:
                if visit(images + [y], vertices | {y}, colors | {c}):
                    return True
        return False
    return any(len(g[x]) >= r + a and visit([x], {x}, set()) for x in g)

def check():
    rng = random.Random(20261207)
    positive = negative = missing_vertex = missing_edge = recolored = 0
    targets = [(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
    for n in range(2, 8):
        v = range(1 << n)
        full = cube(n, n)
        for i in range(45):
            vertices = {x for x in v if i % 5 == 0 or rng.random() < 0.94}
            edges = [(x,y,c) for x,y,c in full
                     if x in vertices and y in vertices and (i % 7 == 0 or rng.random() < 0.94)]
            if i % 3 == 1:
                # Easy way to keep coloring proper while producing non-coordinate colorings:
                # independent disjoint palettes per direction, with three colors per palette.
                edges = [(x,y,3*c+rng.randrange(3)) for x,y,c in edges]
                recolored += 1
            elif i % 3 == 2:
                # A shared palette with no direction restriction, greedily proper.
                rng.shuffle(edges)
                used = {x: set() for x in vertices}
                for j, (x, y, _) in enumerate(edges):
                    c = rng.choice([c for c in range(2*n-1)
                                    if c not in used[x] and c not in used[y]])
                    used[x].add(c)
                    used[y].add(c)
                    edges[j] = (x, y, c)
                recolored += 1
            g = adj(vertices, edges)
            missing_vertex += len(vertices) < len(v)
            missing_edge += any(x in vertices and y in vertices and y not in g[x] for x,y,_ in full)
            for r,a in targets:
                if vertices and 2 * len(edges) > (2*r+a-1) * len(vertices):
                    assert occurs(g,r,a), (n,i,r,a)
                    positive += 1
    for n in range(0, 8):
        for r,a in targets:
            m = min(n,2*r+a-1)
            e = cube(n,m)
            assert len(e) == (m * (1 << (n-1)) if n else 0)
            assert not occurs(adj(range(1 << n),e),r,a)
            negative += 1
    assert positive and recolored and missing_vertex and missing_edge
    print(f"PASS: {positive} strict-density embeddings; {negative} attaining witnesses without a rainbow tree.")
    print(f"Sample hosts: {missing_vertex} nonspanning; {missing_edge} noninduced; {recolored} greedily recolored or using split direction palettes.")

if __name__ == "__main__":
    limit()
    check()
