import numpy as np, math
from lib import *
# BCC reseau, base primitive; triangulation de Delaunay perturbee, verification pavage face-a-face
B=np.array([[1,1,-1],[1,-1,1],[-1,1,1]])/2.0*2
m,T=periodic_delaunay_min(B,[[0,0,0]],return_T=True)
vol=np.abs(np.linalg.det(T[:,1:]-T[:,:1]))/6
print("min solid angle",m,"pi/6",math.pi/6,"tetra par cellule",len(T),"volume total",vol.sum(),"det",abs(np.linalg.det(B)))
print("angles solides distincts (arrondis):",np.unique(np.round(solid_all(T),4)))
