import numpy as np, math, itertools
from scipy.spatial import Delaunay

def solid_all(T):
    """T:(n,4,3). returns (n,4) solid angles (Van Oosterom-Strackee)."""
    T = np.asarray(T, float); out = np.empty((len(T), 4))
    for v in range(4):
        o = [i for i in range(4) if i != v]
        a, b, c = (T[:, i] - T[:, v] for i in o)
        la, lb, lc = (np.linalg.norm(x, axis=1) for x in (a, b, c))
        num = np.abs(np.einsum('ij,ij->i', a, np.cross(b, c)))
        den = la*lb*lc + np.einsum('ij,ij->i', a, b)*lc + np.einsum('ij,ij->i', a, c)*lb + np.einsum('ij,ij->i', b, c)*la
        out[:, v] = 2*np.arctan2(num, den)
    return out

def tmin(P): return float(solid_all(np.array(P, float)[None]).min())

def circumcenters(T):
    p0 = T[:, 0]; A = 2*(T[:, 1:] - p0[:, None]); b = (T[:, 1:]**2).sum(2) - (p0**2).sum(1)[:, None]
    return np.linalg.solve(A, b[..., None])[..., 0] if True else None

def reduce_basis(B):
    B = B.copy(); U = np.eye(3)
    for _ in range(50):
        ch = False
        for i in range(3):
            for j in range(3):
                if i == j: continue
                m = round(B[i] @ B[j] / (B[j] @ B[j]))
                if m: B[i] -= m*B[j]; U[i] -= m*U[j]; ch = True
        if not ch: break
    return B, U

def periodic_delaunay_min(B, F, R=2, noise=1e-7, rng=None, return_T=False):
    """B rows = lattice vectors, F (k,3) fractional coords of the k points of the cell (first may be 0).
    Returns min solid angle over tetra of Delaunay tiling of the periodic set, or 0 if invalid."""
    B = np.asarray(B, float); F = np.asarray(F, float).reshape(-1, 3)
    if abs(np.linalg.det(B)) < 1e-9: return 0.0
    B2, U = reduce_basis(B); F2 = F @ np.linalg.inv(U)
    rng = rng or np.random.default_rng(0)
    g = np.arange(-R, R+1); G = np.array(list(itertools.product(g, g, g)), float)
    fr = (G[:, None, :] + F2[None]).reshape(-1, 3)
    P = fr @ B2 + noise*np.abs(B2).max()*rng.standard_normal((len(fr), 3))
    try: D = Delaunay(P)
    except Exception: return 0.0
    T = P[D.simplices]
    vol = np.abs(np.linalg.det(T[:, 1:] - T[:, :1]))/6
    ok = vol > 1e-14
    T = T[ok]; vol = vol[ok]
    try: cc = circumcenters(T)
    except Exception: return 0.0
    f = cc @ np.linalg.inv(B2) - np.array([0.0123,0.0371,0.0719])
    inside = np.all((f >= 0) & (f < 1), axis=1)
    if abs(vol[inside].sum() - abs(np.linalg.det(B2))) > 1e-4*abs(np.linalg.det(B2)): return 0.0
    s = solid_all(T[inside]).min()
    return (float(s), T[inside]) if return_T else float(s)
