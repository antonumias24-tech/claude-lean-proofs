"""Vérifications de Claude pour MO 161481 : angles solides minimaux de pavages de R^3 par tétraèdres."""
import numpy as np, math
def solid(P, v):
    a, b, c = [P[i] - P[v] for i in range(4) if i != v]
    la, lb, lc = map(np.linalg.norm, (a, b, c))
    return 2 * math.atan2(abs(np.dot(a, np.cross(b, c))), la*lb*lc + np.dot(a, b)*lc + np.dot(a, c)*lb + np.dot(b, c)*la)
def mins(P): return min(solid(np.array(P, float), v) for v in range(4))
print("tetraedre regulier   ", mins([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]), "arccos(23/27) =", math.acos(23/27))
print("quart d'octaedre FCC ", mins([(0,0,1),(0,0,-1),(1,0,0),(0,1,0)]))
print("disphenoide BCC      ", mins([(0,0,0),(2,0,0),(1,1,1),(1,1,-1)]), "pi/6 =", math.pi/6)
