module
public import Hepta.FineTable

@[expose] public section
namespace Hepta.Dial
open Complex
open scoped ComplexConjugate

open Real (pi)
open Q42


def stride : ℤ := 23*2^26
def scale : ℤ := 630*stride
def unit : ℤ := 10000000
def den : ℤ := scale*1000000
def nearest (k : ℤ) := (k+stride/2)/stride
def rem (k : ℤ) := k-nearest k*stride
def part (k : ℤ) := rem k*3141593
def cs (n : ℤ) := Fine.cosine (n%1260).toNat

def num (k : ℤ) :=
  let n := nearest k
  let u := part k
  cs n*(2*den*den-u*u) - 2*cs (n-315)*u*den

def denom : ℤ := 2000*den*den
def cos (k : ℤ) := num k / denom
def sin (k : ℤ) := cos (scale/2-k)

end Hepta.Dial

