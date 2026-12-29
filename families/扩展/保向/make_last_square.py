"""Optional regeneration only. Uses python-flint 0.9.0 to suggest short bases.
No property of this program or of the external package is assumed by the verifier.
"""
import gzip
from flint import fmpz_mat, nmod_mat
from last_square import FILE, equations, masks


def basis(mask):
    # z_j = u_j, z_{j+15} = u_j + 2v_j for j<15.
    A = nmod_mat([[x+y for x,y in zip(row[:15],row[15:])] +
                  [2*z for z in row[15:]] for row in equations(mask)], 131)
    T, k = A.rref()
    assert k == 15
    W = [list(map(int,row)) for row in T.tolist()]
    roots = [next(i for i,v in enumerate(row) if v) for row in W]
    Z = []
    for i in range(30):
        row = [0]*30
        if i in roots:
            row[i] = 131
        else:
            row[i] = 1
            for j,r in enumerate(roots):
                row[r] = -W[j][i]
        Z.append(row[:15]+[row[j]+2*row[j+15] for j in range(15)])
    return fmpz_mat(Z).lll().tolist()


if __name__ == "__main__":
    with gzip.GzipFile(filename=str(FILE), mode="wb", mtime=0) as out:
        for mask in masks():
            out.write(f"{mask}\n".encode("ascii"))
            for row in basis(mask):
                out.write((" ".join(map(str,row))+"\n").encode("ascii"))
