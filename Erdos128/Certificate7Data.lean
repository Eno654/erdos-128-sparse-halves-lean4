module
public import Erdos128.Classification7

@[expose] public section

namespace Erdos128

def W_rho1_nat : Nat := 700000
def W_R1_nat   : Nat := 8820000
def W_R1e_nat  : Nat := 36229760000
def W_R1r_nat  : Nat := 29130360000
def W_nea_nat  : Nat := 1737848000
def W_nem_nat  : Nat := 3654700
def CERT_MARGIN_NAT : Nat := 5774391645344

structure Graph7 where
  e01 : Nat
  e02 : Nat
  e03 : Nat
  e04 : Nat
  e05 : Nat
  e06 : Nat
  e12 : Nat
  e13 : Nat
  e14 : Nat
  e15 : Nat
  e16 : Nat
  e23 : Nat
  e24 : Nat
  e25 : Nat
  e26 : Nat
  e34 : Nat
  e35 : Nat
  e36 : Nat
  e45 : Nat
  e46 : Nat
  e56 : Nat

def gEdge (g : Graph7) (u v : Nat) : Nat :=
  match u, v with
  | 0, 1 => g.e01
  | 1, 0 => g.e01
  | 0, 2 => g.e02
  | 2, 0 => g.e02
  | 0, 3 => g.e03
  | 3, 0 => g.e03
  | 0, 4 => g.e04
  | 4, 0 => g.e04
  | 0, 5 => g.e05
  | 5, 0 => g.e05
  | 0, 6 => g.e06
  | 6, 0 => g.e06
  | 1, 2 => g.e12
  | 2, 1 => g.e12
  | 1, 3 => g.e13
  | 3, 1 => g.e13
  | 1, 4 => g.e14
  | 4, 1 => g.e14
  | 1, 5 => g.e15
  | 5, 1 => g.e15
  | 1, 6 => g.e16
  | 6, 1 => g.e16
  | 2, 3 => g.e23
  | 3, 2 => g.e23
  | 2, 4 => g.e24
  | 4, 2 => g.e24
  | 2, 5 => g.e25
  | 5, 2 => g.e25
  | 2, 6 => g.e26
  | 6, 2 => g.e26
  | 3, 4 => g.e34
  | 4, 3 => g.e34
  | 3, 5 => g.e35
  | 5, 3 => g.e35
  | 3, 6 => g.e36
  | 6, 3 => g.e36
  | 4, 5 => g.e45
  | 5, 4 => g.e45
  | 4, 6 => g.e46
  | 6, 4 => g.e46
  | 5, 6 => g.e56
  | 6, 5 => g.e56
  | _, _ => 0

def canonG7 (idx : Nat) : Graph7 :=
  match idx with
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0⟩
  | 11 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0⟩
  | 12 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0⟩
  | 13 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩
  | 14 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩
  | 15 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩
  | 16 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩
  | 17 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩
  | 18 => ⟨0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩
  | 19 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0⟩
  | 20 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0⟩
  | 21 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0⟩
  | 22 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0⟩
  | 23 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0⟩
  | 24 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0⟩
  | 25 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0⟩
  | 26 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0⟩
  | 27 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0⟩
  | 28 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0⟩
  | 29 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0⟩
  | 30 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0⟩
  | 31 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0⟩
  | 32 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0⟩
  | 33 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 34 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 35 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 36 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 37 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 38 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 39 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 40 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0⟩
  | 41 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0⟩
  | 42 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0⟩
  | 43 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0⟩
  | 44 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0⟩
  | 45 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0⟩
  | 46 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0⟩
  | 47 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0⟩
  | 48 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0⟩
  | 49 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0⟩
  | 50 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0⟩
  | 51 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0⟩
  | 52 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0⟩
  | 53 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0⟩
  | 54 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0⟩
  | 55 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 56 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 57 => ⟨0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 58 => ⟨0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 59 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 60 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 61 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 62 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 63 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 0⟩
  | 64 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0⟩
  | 65 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0⟩
  | 66 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0⟩
  | 67 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0⟩
  | 68 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0⟩
  | 69 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 70 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 71 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 72 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 73 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 74 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 75 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 76 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 77 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 78 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 79 => ⟨0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0⟩
  | 80 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
  | 81 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1⟩
  | 82 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1⟩
  | 83 => ⟨0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1⟩
  | 84 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1⟩
  | 85 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1⟩
  | 86 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1⟩
  | 87 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1⟩
  | 88 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1⟩
  | 89 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1⟩
  | 90 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1⟩
  | 91 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1⟩
  | 92 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1⟩
  | 93 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1⟩
  | 94 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1⟩
  | 95 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1⟩
  | 96 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1⟩
  | 97 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1⟩
  | 98 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1⟩
  | 99 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1⟩
  | 100 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1⟩
  | 101 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1⟩
  | 102 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1⟩
  | 103 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1⟩
  | 104 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1⟩
  | 105 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1⟩
  | 106 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def checkCanonG7Match : Bool :=
  (List.range 107).all fun idx =>
    let g := canonG7 idx
    let rows := canonRows7 idx
    (List.range 7).all fun i =>
      (List.range 7).all fun j =>
        (gEdge g i j == 1) == hasEdgeRows rows i j

theorem checkCanonG7Match_true : checkCanonG7Match = true := by decide

def flagCode14G (g : Graph7) (a x y z : Nat) : Nat :=
  let bax := gEdge g a x; let bay := gEdge g a y; let baz := gEdge g a z
  let bxy := gEdge g x y; let bxz := gEdge g x z; let byz := gEdge g y z
  let c1 := bax + 2 * bay + 4 * baz + 8 * bxy + 16 * bxz + 32 * byz
  let c2 := bax + 2 * baz + 4 * bay + 8 * bxz + 16 * bxy + 32 * byz
  let c3 := bay + 2 * bax + 4 * baz + 8 * bxy + 16 * byz + 32 * bxz
  let c4 := bay + 2 * baz + 4 * bax + 8 * byz + 16 * bxy + 32 * bxz
  let c5 := baz + 2 * bax + 4 * bay + 8 * bxz + 16 * byz + 32 * bxy
  let c6 := baz + 2 * bay + 4 * bax + 8 * byz + 16 * bxz + 32 * bxy
  min (min (min c1 c2) (min c3 c4)) (min c5 c6)

def flagCode35G (g : Graph7) (a b c x y : Nat) : Nat :=
  let base := gEdge g a b + 2 * gEdge g a c + 16 * gEdge g b c + 512 * gEdge g x y
  let eax := gEdge g a x; let eay := gEdge g a y
  let ebx := gEdge g b x; let eby := gEdge g b y
  let ecx := gEdge g c x; let ecy := gEdge g c y
  let c1 := base + 4 * eax + 8 * eay + 32 * ebx + 64 * eby + 128 * ecx + 256 * ecy
  let c2 := base + 4 * eay + 8 * eax + 32 * eby + 64 * ebx + 128 * ecy + 256 * ecx
  min c1 c2

def blkWts0 (code : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (if code < 12 then (if code < 7 then (if code < 1 then (if code == 0 then (3, 0, 11, 0, 0, 6, 2, 0) else (0, 0, 0, 0, 0, 0, 0, 0)) else if code == 1 then (0, 20000, 15975, 0, 0, 10026, 0, 3172) else (if code == 3 then (7744, 0, 10891, 0, 12939, 0, 0, 13026) else (0, 0, 0, 0, 0, 0, 0, 0))) else if code == 7 then (4546, 0, 0, 1533, 3024, 0, 0, 8746) else (if code < 9 then (if code == 8 then (19718, 0, 1301, 0, 0, 1383, 7251, 0) else (0, 0, 0, 0, 0, 0, 0, 0)) else if code == 9 then (5401, 0, 0, 9715, 15936, 0, 2103, 0) else (0, 0, 0, 0, 0, 0, 0, 0))) else if code == 12 then (0, 5269, 0, 9002, 0, 1431, 14673, 0) else (if code < 25 then (if code < 24 then (if code == 13 then (0, 14913, 0, 6054, 15800, 0, 18050, 0) else (0, 0, 0, 0, 0, 0, 0, 0)) else if code == 24 then (0, 16593, 0, 20000, 0, 10545, 0, 16501) else (0, 0, 0, 0, 0, 0, 0, 0)) else if code == 25 then (0, 1744, 14278, 0, 736, 0, 0, 11935) else (if code < 30 then (if code == 26 then (15125, 0, 0, 12353, 0, 20000, 0, 2915) else (0, 0, 0, 0, 0, 0, 0, 0)) else if code == 30 then (942, 0, 11792, 0, 0, 17401, 20000, 0) else (0, 0, 0, 0, 0, 0, 0, 0))))

def blkWts1 (code : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (if code < 236 then (if code < 136 then (if code < 44 then (if code < 32 then (if code < 4 then (if code == 0 then (0, 0, 0, 0, 0, 3, 0, 0, 7, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 4 then (7168, 0, 0, 9195, 13161, 0, 0, 15193, 2614, 0) else (if code == 12 then (0, 4554, 5467, 0, 11390, 0, 0, 3893, 0, 2701) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 32 then (3209, 0, 17070, 0, 13168, 0, 0, 2555, 2629, 0) else (if code < 40 then (if code == 36 then (20000, 0, 0, 2814, 0, 7623, 0, 2235, 11944, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 40 then (2838, 0, 2236, 0, 8868, 0, 13303, 0, 0, 823) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 44 then (0, 4455, 0, 1975, 0, 5708, 7200, 0, 4591, 0) else (if code < 108 then (if code < 100 then (if code == 96 then (0, 2039, 0, 10148, 11392, 0, 0, 655, 0, 2698) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 100 then (0, 5518, 4920, 0, 0, 5713, 0, 3113, 4579, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 108 then (127, 0, 0, 856, 3297, 0, 246, 0, 9191, 0) else (if code < 132 then (if code == 128 then (0, 10377, 0, 7875, 13155, 0, 17758, 0, 2602, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 132 then (0, 6186, 6101, 0, 0, 7625, 326, 0, 11939, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)))) else if code == 136 then (0, 878, 0, 4847, 8878, 0, 0, 1916, 0, 803) else (if code < 196 then (if code < 168 then (if code < 160 then (if code == 140 then (3899, 0, 0, 3366, 0, 5712, 13151, 0, 4584, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 160 then (0, 13815, 0, 3286, 0, 7624, 1919, 0, 11941, 0) else (if code == 164 then (0, 0, 0, 0, 9264, 0, 2, 0, 1925, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 168 then (0, 163, 6117, 0, 2683, 0, 2623, 0, 1895, 0) else (if code < 192 then (if code == 172 then (10550, 0, 7230, 0, 7411, 0, 0, 7346, 0, 18106) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 192 then (0, 1960, 2611, 0, 8873, 0, 0, 11384, 0, 814) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 196 then (0, 73, 0, 11356, 2682, 0, 443, 0, 1893, 0) else (if code < 224 then (if code < 204 then (if code == 200 then (236, 0, 5239, 0, 2684, 0, 0, 3062, 1897, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 204 then (710, 0, 817, 0, 0, 1463, 0, 7272, 19993, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 224 then (5269, 0, 4994, 0, 0, 5715, 6541, 0, 4576, 0) else (if code < 232 then (if code == 228 then (4724, 0, 0, 13422, 7415, 0, 0, 1241, 0, 18098) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 232 then (318, 0, 0, 1516, 0, 1460, 0, 1218, 20000, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))))) else if code == 236 then (0, 3198, 0, 422, 6595, 0, 0, 4920, 0, 129) else (if code < 544 then (if code < 428 then (if code < 416 then (if code < 388 then (if code == 384 then (6594, 0, 4682, 0, 11388, 0, 4550, 0, 0, 2704) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 388 then (0, 815, 0, 3019, 0, 5707, 0, 13738, 4594, 0) else (if code == 396 then (0, 39, 1857, 0, 3297, 0, 0, 31, 9191, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 416 then (1619, 0, 0, 1555, 0, 5705, 0, 10036, 4598, 0) else (if code < 424 then (if code == 420 then (0, 15272, 6192, 0, 7408, 0, 8570, 0, 0, 18113) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 424 then (0, 1029, 700, 0, 0, 1466, 8513, 0, 19987, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 428 then (989, 0, 916, 0, 6591, 0, 710, 0, 0, 136) else (if code < 492 then (if code < 484 then (if code == 480 then (0, 88, 0, 1000, 3297, 0, 0, 203, 9191, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 484 then (2209, 0, 0, 493, 6593, 0, 4213, 0, 0, 133) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 492 then (0, 0, 0, 0, 0, 2730, 0, 5, 0, 12423) else (if code < 516 then (if code == 512 then (0, 0, 0, 0, 0, 20000, 0, 3, 502, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 516 then (160, 0, 10773, 0, 0, 16922, 4802, 0, 0, 10523) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)))) else if code == 544 then (72, 0, 0, 20000, 0, 16924, 803, 0, 0, 10527) else (if code < 672 then (if code < 640 then (if code < 552 then (if code == 548 then (0, 17031, 348, 0, 0, 5282, 0, 20000, 3665, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 552 then (708, 0, 5073, 0, 0, 11133, 15373, 0, 0, 6685) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 640 then (0, 231, 9226, 0, 0, 16920, 0, 5625, 0, 10519) else (if code < 648 then (if code == 644 then (5267, 0, 0, 754, 0, 5297, 2883, 0, 3636, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 648 then (0, 219, 0, 10996, 0, 11122, 0, 2220, 0, 6661) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 672 then (11764, 0, 406, 0, 0, 5289, 17119, 0, 3652, 0) else (if code < 704 then (if code < 680 then (if code == 676 then (0, 0, 0, 0, 11042, 0, 0, 1, 0, 7590) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 680 then (0, 7988, 4106, 0, 0, 13442, 7922, 0, 0, 4235) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 704 then (0, 489, 5923, 0, 0, 11128, 0, 13165, 0, 6674) else (if code < 712 then (if code == 708 then (0, 3577, 0, 7623, 0, 13446, 1331, 0, 0, 4243) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 712 then (11565, 0, 3517, 0, 0, 13439, 0, 9264, 0, 4228) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0))))))

def blkWts2 (code : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (if code < 216 then (if code < 116 then (if code < 52 then (if code < 28 then (if code < 20 then (if code == 16 then (0, 9314, 0, 10032, 0, 2182, 1386, 0, 18284, 0, 0, 9775) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 20 then (20000, 0, 16612, 0, 4606, 0, 2061, 0, 5751, 0, 7897, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 28 then (0, 3260, 8474, 0, 1180, 0, 4817, 0, 6121, 0, 10019, 0) else (if code == 48 then (10004, 0, 1708, 0, 0, 16095, 0, 16237, 3522, 0, 0, 777) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 52 then (2418, 0, 3611, 0, 0, 6513, 0, 6179, 0, 8030, 0, 2660) else (if code < 60 then (if code == 56 then (0, 7782, 0, 5776, 0, 927, 13813, 0, 9067, 0, 11502, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 60 then (1750, 0, 0, 4243, 0, 513, 0, 6488, 9803, 0, 2749, 0) else (if code == 112 then (0, 8018, 8865, 0, 20000, 0, 0, 1465, 8165, 0, 0, 21) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)))) else if code == 116 then (0, 1793, 0, 712, 10994, 0, 4559, 0, 1449, 0, 0, 1972) else (if code < 152 then (if code < 144 then (if code == 124 then (0, 229, 0, 3181, 0, 5847, 0, 161, 0, 6505, 0, 17801) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 144 then (13102, 0, 0, 10598, 9769, 0, 15444, 0, 0, 1346, 0, 2052) else (if code == 148 then (3791, 0, 0, 3846, 7497, 0, 1223, 0, 0, 8769, 271, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 152 then (0, 8988, 0, 889, 0, 11136, 1691, 0, 10915, 0, 11868, 0) else (if code < 208 then (if code == 156 then (2036, 0, 0, 1355, 0, 3239, 9810, 0, 6497, 0, 0, 4404) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 208 then (0, 6737, 0, 7769, 0, 6797, 4742, 0, 2892, 0, 7337, 0) else (if code == 212 then (0, 9665, 0, 9997, 5743, 0, 0, 971, 0, 1671, 0, 2337) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))))) else if code == 216 then (0, 10760, 0, 2530, 0, 7354, 0, 1789, 0, 2167, 0, 7342) else (if code < 564 then (if code < 412 then (if code < 400 then (if code == 220 then (0, 4019, 11757, 0, 9839, 0, 0, 4353, 0, 2674, 0, 6668) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 400 then (0, 9558, 20000, 0, 745, 0, 0, 653, 7045, 0, 0, 8122) else (if code == 404 then (0, 3409, 7334, 0, 0, 4571, 0, 6582, 2838, 0, 0, 4144) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 412 then (498, 0, 0, 11715, 7407, 0, 0, 11440, 0, 3649, 0, 8245) else (if code < 532 then (if code == 528 then (4552, 0, 6647, 0, 2186, 0, 393, 0, 0, 929, 3490, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 532 then (3932, 0, 0, 7475, 0, 8536, 4208, 0, 0, 3512, 10635, 0) else (if code == 560 then (0, 3375, 0, 2475, 6380, 0, 0, 1856, 0, 10646, 9660, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)))) else if code == 564 then (0, 10584, 3529, 0, 0, 2154, 0, 20000, 0, 13138, 10563, 0) else (if code < 664 then (if code < 656 then (if code == 568 then (0, 934, 11126, 0, 0, 13429, 19847, 0, 0, 607, 0, 923) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 656 then (0, 4373, 5725, 0, 0, 7343, 1949, 0, 0, 12072, 2688, 0) else (if code == 660 then (0, 8830, 2379, 0, 5075, 0, 17151, 0, 0, 20000, 0, 291) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))) else if code == 664 then (0, 16, 0, 4735, 9792, 0, 0, 11192, 6589, 0, 20000, 0) else (if code < 724 then (if code == 720 then (0, 397, 29, 0, 0, 4677, 3475, 0, 0, 10440, 13915, 0) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)) else if code == 724 then (8480, 0, 0, 4914, 0, 92, 0, 251, 0, 1832, 0, 2751) else (if code == 728 then (8106, 0, 0, 3070, 0, 3670, 0, 2883, 0, 1499, 0, 3224) else (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0))))))

def blkWts3 (code : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (if code < 210 then (if code < 62 then (if code < 50 then (if code < 22 then (if code == 18 then (0, 20000, 0, 0, 0, 2190) else (0, 0, 0, 0, 0, 0)) else if code == 22 then (0, 5807, 6222, 0, 0, 6880) else (if code == 30 then (11999, 0, 0, 6972, 1273, 0) else (0, 0, 0, 0, 0, 0))) else if code == 50 then (0, 5807, 0, 6222, 0, 6880) else (if code < 58 then (if code == 54 then (1939, 0, 0, 0, 0, 1976) else (0, 0, 0, 0, 0, 0)) else if code == 58 then (11017, 0, 0, 0, 0, 10953) else (0, 0, 0, 0, 0, 0))) else if code == 62 then (0, 13428, 0, 4406, 0, 123) else (if code < 126 then (if code < 118 then (if code == 114 then (11999, 0, 6972, 0, 1273, 0) else (0, 0, 0, 0, 0, 0)) else if code == 118 then (0, 13428, 4406, 0, 0, 123) else (0, 0, 0, 0, 0, 0)) else if code == 126 then (0, 949, 0, 0, 480, 0) else (if code < 154 then (if code == 146 then (0, 2003, 0, 0, 0, 7266) else (0, 0, 0, 0, 0, 0)) else if code == 154 then (4640, 0, 0, 20000, 0, 1780) else (0, 0, 0, 0, 0, 0)))) else if code == 210 then (4640, 0, 20000, 0, 0, 1780) else (if code < 566 then (if code < 530 then (if code < 402 then (if code == 218 then (11450, 0, 0, 0, 0, 4242) else (0, 0, 0, 0, 0, 0)) else if code == 402 then (1633, 0, 0, 0, 0, 1630) else (0, 0, 0, 0, 0, 0)) else if code == 530 then (0, 1063, 0, 0, 6703, 0) else (if code < 562 then (if code == 534 then (7484, 0, 0, 10151, 1156, 0) else (0, 0, 0, 0, 0, 0)) else if code == 562 then (7484, 0, 10151, 0, 1156, 0) else (0, 0, 0, 0, 0, 0))) else if code == 566 then (9362, 0, 0, 0, 0, 3397) else (if code < 666 then (if code < 658 then (if code == 570 then (0, 3331, 0, 0, 20000, 0) else (0, 0, 0, 0, 0, 0)) else if code == 658 then (7796, 0, 0, 0, 13450, 0) else (0, 0, 0, 0, 0, 0)) else if code == 666 then (0, 2762, 14824, 0, 1115, 0) else (if code < 730 then (if code == 722 then (0, 2762, 0, 14824, 1115, 0) else (0, 0, 0, 0, 0, 0)) else if code == 730 then (758, 0, 0, 0, 13372, 0) else (0, 0, 0, 0, 0, 0)))))

def pairBlk0 (c1 c2 : Nat) : Nat × Nat :=
  let (p0, n0, p1, n1, p2, n2, p3, n3) := blkWts0 c1
  let (q0, m0, q1, m1, q2, m2, q3, m3) := blkWts0 c2
  (1289484 * (p0 * q0 + n0 * m0) + 5428584 * (p1 * q1 + n1 * m1) + 15874740 * (p2 * q2 + n2 * m2) + 89789616 * (p3 * q3 + n3 * m3), 1289484 * (p0 * m0 + n0 * q0) + 5428584 * (p1 * m1 + n1 * q1) + 15874740 * (p2 * m2 + n2 * q2) + 89789616 * (p3 * m3 + n3 * q3))

def pairBlk1 (c1 c2 : Nat) : Nat × Nat :=
  let (p0, n0, p1, n1, p2, n2, p3, n3, p4, n4) := blkWts1 c1
  let (q0, m0, q1, m1, q2, m2, q3, m3, q4, m4) := blkWts1 c2
  (579544 * (p0 * q0 + n0 * m0) + 713300 * (p1 * q1 + n1 * m1) + 546812 * (p2 * q2 + n2 * m2) + 2634044 * (p3 * q3 + n3 * m3) + 3914652 * (p4 * q4 + n4 * m4), 579544 * (p0 * m0 + n0 * q0) + 713300 * (p1 * m1 + n1 * q1) + 546812 * (p2 * m2 + n2 * q2) + 2634044 * (p3 * m3 + n3 * q3) + 3914652 * (p4 * m4 + n4 * q4))

def pairBlk2 (c1 c2 : Nat) : Nat × Nat :=
  let (p0, n0, p1, n1, p2, n2, p3, n3, p4, n4, p5, n5) := blkWts2 c1
  let (q0, m0, q1, m1, q2, m2, q3, m3, q4, m4, q5, m5) := blkWts2 c2
  (444304 * (p0 * q0 + n0 * m0) + 1020628 * (p1 * q1 + n1 * m1) + 1537648 * (p2 * q2 + n2 * m2) + 2257668 * (p3 * q3 + n3 * m3) + 6833288 * (p4 * q4 + n4 * m4) + 11220356 * (p5 * q5 + n5 * m5), 444304 * (p0 * m0 + n0 * q0) + 1020628 * (p1 * m1 + n1 * q1) + 1537648 * (p2 * m2 + n2 * q2) + 2257668 * (p3 * m3 + n3 * q3) + 6833288 * (p4 * m4 + n4 * q4) + 11220356 * (p5 * m5 + n5 * q5))

def pairBlk3 (c1 c2 : Nat) : Nat × Nat :=
  let (p0, n0, p1, n1, p2, n2) := blkWts3 c1
  let (q0, m0, q1, m1, q2, m2) := blkWts3 c2
  (952280 * (p0 * q0 + n0 * m0) + 1853404 * (p1 * q1 + n1 * m1) + 7226268 * (p2 * q2 + n2 * m2), 952280 * (p0 * m0 + n0 * q0) + 1853404 * (p1 * m1 + n1 * q1) + 7226268 * (p2 * m2 + n2 * q2))

def addPN (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, a.2 + b.2)

def rem6 (a : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  match a with
  | 0 => (1, 2, 3, 4, 5, 6) | 1 => (0, 2, 3, 4, 5, 6) | 2 => (0, 1, 3, 4, 5, 6)
  | 3 => (0, 1, 2, 4, 5, 6) | 4 => (0, 1, 2, 3, 5, 6) | 5 => (0, 1, 2, 3, 4, 6)
  | _ => (0, 1, 2, 3, 4, 5)

def evalSosBlk0One (g : Graph7) (a : Nat) : Nat × Nat :=
  let (r0, r1, r2, r3, r4, r5) := rem6 a
  let t0 := pairBlk0 (flagCode14G g a r0 r1 r2) (flagCode14G g a r3 r4 r5)
  let t1 := pairBlk0 (flagCode14G g a r0 r1 r3) (flagCode14G g a r2 r4 r5)
  let t2 := pairBlk0 (flagCode14G g a r0 r1 r4) (flagCode14G g a r2 r3 r5)
  let t3 := pairBlk0 (flagCode14G g a r0 r1 r5) (flagCode14G g a r2 r3 r4)
  let t4 := pairBlk0 (flagCode14G g a r0 r2 r3) (flagCode14G g a r1 r4 r5)
  let t5 := pairBlk0 (flagCode14G g a r0 r2 r4) (flagCode14G g a r1 r3 r5)
  let t6 := pairBlk0 (flagCode14G g a r0 r2 r5) (flagCode14G g a r1 r3 r4)
  let t7 := pairBlk0 (flagCode14G g a r0 r3 r4) (flagCode14G g a r1 r2 r5)
  let t8 := pairBlk0 (flagCode14G g a r0 r3 r5) (flagCode14G g a r1 r2 r4)
  let t9 := pairBlk0 (flagCode14G g a r0 r4 r5) (flagCode14G g a r1 r2 r3)
  addPN (addPN (addPN t0 t1) (addPN t2 t3)) (addPN (addPN (addPN t4 t5) (addPN t6 t7)) (addPN t8 t9))

def evalSosBlk0G (g : Graph7) : Nat × Nat :=
  addPN (addPN (addPN (evalSosBlk0One g 0) (evalSosBlk0One g 1)) (addPN (evalSosBlk0One g 2) (evalSosBlk0One g 3)))
        (addPN (addPN (evalSosBlk0One g 4) (evalSosBlk0One g 5)) (evalSosBlk0One g 6))

def rem4Of (a b c : Nat) : Nat × Nat × Nat × Nat :=
  let l := [0, 1, 2, 3, 4, 5, 6].filter fun w => w != a && w != b && w != c
  (l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0)

/-- Per-(a, b) balanced reduction keeps kernel thunk depth < 100! -/
def evalSosBlk123AB (g : Graph7) (a b : Nat) : Nat × Nat :=
  if b == a then (0, 0) else
  let eab := gEdge g a b
  let oneC (c : Nat) : Nat × Nat :=
    if c == a || c == b then (0, 0) else
    let eac := gEdge g a c; let ebc := gEdge g b c
    if eab == 0 && eac == 0 && ebc == 0 then
      let (r0, r1, r2, r3) := rem4Of a b c
      addPN (addPN (pairBlk1 (flagCode35G g a b c r0 r1) (flagCode35G g a b c r2 r3))
                   (pairBlk1 (flagCode35G g a b c r0 r2) (flagCode35G g a b c r1 r3)))
            (pairBlk1 (flagCode35G g a b c r0 r3) (flagCode35G g a b c r1 r2))
    else if eab == 0 && eac == 0 && ebc == 1 then
      let (r0, r1, r2, r3) := rem4Of a b c
      addPN (addPN (pairBlk2 (flagCode35G g a b c r0 r1) (flagCode35G g a b c r2 r3))
                   (pairBlk2 (flagCode35G g a b c r0 r2) (flagCode35G g a b c r1 r3)))
            (pairBlk2 (flagCode35G g a b c r0 r3) (flagCode35G g a b c r1 r2))
    else if eab == 0 && eac == 1 && ebc == 1 then
      let (r0, r1, r2, r3) := rem4Of a b c
      addPN (addPN (pairBlk3 (flagCode35G g a b c r0 r1) (flagCode35G g a b c r2 r3))
                   (pairBlk3 (flagCode35G g a b c r0 r2) (flagCode35G g a b c r1 r3)))
            (pairBlk3 (flagCode35G g a b c r0 r3) (flagCode35G g a b c r1 r2))
    else (0, 0)
  addPN (addPN (addPN (oneC 0) (oneC 1)) (addPN (oneC 2) (oneC 3)))
        (addPN (addPN (oneC 4) (oneC 5)) (oneC 6))

def evalSosBlk123A (g : Graph7) (a : Nat) : Nat × Nat :=
  addPN (addPN (addPN (evalSosBlk123AB g a 0) (evalSosBlk123AB g a 1)) (addPN (evalSosBlk123AB g a 2) (evalSosBlk123AB g a 3)))
        (addPN (addPN (evalSosBlk123AB g a 4) (evalSosBlk123AB g a 5)) (evalSosBlk123AB g a 6))

def evalSosBlk123G (g : Graph7) : Nat × Nat :=
  addPN (addPN (addPN (evalSosBlk123A g 0) (evalSosBlk123A g 1)) (addPN (evalSosBlk123A g 2) (evalSosBlk123A g 3)))
        (addPN (addPN (evalSosBlk123A g 4) (evalSosBlk123A g 5)) (evalSosBlk123A g 6))

/-- Per-(u, v) helper functions for balanced inequality evaluation. -/
def inU7 (g : Graph7) (u v w : Nat) : Nat :=
  if gEdge g u w == 1 || gEdge g v w == 1 then 1 else 0

def pairStep7 (g : Graph7) (u v y1 y2 w0 w1 w2 : Nat)
    (st : Nat × Nat × Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let (a, b, c, d, e, f) := st
  let axy := gEdge g y1 y2
  let noncross := if axy == 1 && (gEdge g u y1 * gEdge g v y2 + gEdge g u y2 * gEdge g v y1 == 0) then 1 else 0
  let auCnt := gEdge g u w0 + gEdge g u w1 + gEdge g u w2
  let e3 := 2 * (gEdge g w0 w1 + gEdge g w0 w2 + gEdge g w1 w2)
  if noncross == 1 then (a + 12, b + 12, c + 4 * auCnt, d + 4 * auCnt, e + 2 * e3, f + 2 * e3)
  else (a, b + 12, c, d + 4 * auCnt, e, f + 2 * e3)

def zStep7 (g : Graph7) (u v z uRem axy uy : Nat)
    (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let (ap, an, mp, mn) := st
  let eu := gEdge g u z; let ev := gEdge g v z
  if eu == 0 then st else
  let m2 := if uRem == 2 then 2 else 0
  if ev == 0 then
    (ap + 2 * (800000 * uy + (2420000 + 4000000 * m2) * axy + 918720 * uRem),
     an + 2 * (4400000 * uRem * axy + 505296 + 918720 * m2), mp, mn)
  else
    (ap, an,
     mp + 2 * (28000000 * uy + (64980000 + 100000000 * m2) * axy + 23803200 * uRem),
     mn + 2 * (114000000 * uRem * axy + 13567824 + 23803200 * m2))

def pairNE7 (g : Graph7) (u v y1 y2 uy1 uy2 w0 uw0 w1 uw1 w2 uw2 : Nat)
    (st : Nat × Nat × Nat × Nat) : Nat × Nat × Nat × Nat :=
  let axy := gEdge g y1 y2
  let uy := axy * uy1 * uy2
  let uTot := uw0 + uw1 + uw2
  let st := zStep7 g u v w0 (uTot - uw0) axy uy st
  let st := zStep7 g u v w1 (uTot - uw1) axy uy st
  zStep7 g u v w2 (uTot - uw2) axy uy st

def evalIneqUV_edge (g : Graph7) (u v q0 q1 q2 q3 q4 : Nat) : Nat × Nat :=
  let st := pairStep7 g u v q0 q1 q2 q3 q4 (0, 0, 0, 0, 0, 0)
  let st := pairStep7 g u v q0 q2 q1 q3 q4 st
  let st := pairStep7 g u v q0 q3 q1 q2 q4 st
  let st := pairStep7 g u v q0 q4 q1 q2 q3 st
  let st := pairStep7 g u v q1 q2 q0 q3 q4 st
  let st := pairStep7 g u v q1 q3 q0 q2 q4 st
  let st := pairStep7 g u v q1 q4 q0 q2 q3 st
  let st := pairStep7 g u v q2 q3 q0 q1 q4 st
  let st := pairStep7 g u v q2 q4 q0 q1 q3 st
  let st := pairStep7 g u v q3 q4 q0 q1 q2 st
  (W_R1_nat * 10000 * st.1 + W_R1e_nat * 10000 * st.2.2.1 + W_R1r_nat * 10000 * st.2.2.2.2.1,
   W_R1_nat * 2088 * st.2.1 + W_R1e_nat * 2088 * st.2.2.2.1 + W_R1r_nat * 2088 * st.2.2.2.2.2)

def evalIneqUV_ne (g : Graph7) (u v q0 q1 q2 q3 q4 : Nat) : Nat × Nat :=
  let u0 := inU7 g u v q0; let u1 := inU7 g u v q1; let u2 := inU7 g u v q2
  let u3 := inU7 g u v q3; let u4 := inU7 g u v q4
  let st := pairNE7 g u v q0 q1 u0 u1 q2 u2 q3 u3 q4 u4 (0, 0, 0, 0)
  let st := pairNE7 g u v q0 q2 u0 u2 q1 u1 q3 u3 q4 u4 st
  let st := pairNE7 g u v q0 q3 u0 u3 q1 u1 q2 u2 q4 u4 st
  let st := pairNE7 g u v q0 q4 u0 u4 q1 u1 q2 u2 q3 u3 st
  let st := pairNE7 g u v q1 q2 u1 u2 q0 u0 q3 u3 q4 u4 st
  let st := pairNE7 g u v q1 q3 u1 u3 q0 u0 q2 u2 q4 u4 st
  let st := pairNE7 g u v q1 q4 u1 u4 q0 u0 q2 u2 q3 u3 st
  let st := pairNE7 g u v q2 q3 u2 u3 q0 u0 q1 u1 q4 u4 st
  let st := pairNE7 g u v q2 q4 u2 u4 q0 u0 q1 u1 q3 u3 st
  let st := pairNE7 g u v q3 q4 u3 u4 q0 u0 q1 u1 q2 u2 st
  (W_nea_nat * st.1 + W_nem_nat * st.2.2.1, W_nea_nat * st.2.1 + W_nem_nat * st.2.2.2)

/-- Per-(u, v) balanced inequality contribution (returns `(pos, neg)` for pair `(u, v)`). -/
def evalIneqUV (g : Graph7) (u v : Nat) : Nat × Nat :=
  if u == v then (0, 0) else
  let r5 := [0, 1, 2, 3, 4, 5, 6].filter fun w => w != u && w != v
  let q0 := r5.getD 0 0; let q1 := r5.getD 1 0; let q2 := r5.getD 2 0; let q3 := r5.getD 3 0; let q4 := r5.getD 4 0
  if gEdge g u v == 1 then evalIneqUV_edge g u v q0 q1 q2 q3 q4
  else evalIneqUV_ne g u v q0 q1 q2 q3 q4

def evalIneqU (g : Graph7) (u : Nat) : Nat × Nat :=
  addPN (addPN (addPN (evalIneqUV g u 0) (evalIneqUV g u 1)) (addPN (evalIneqUV g u 2) (evalIneqUV g u 3)))
        (addPN (addPN (evalIneqUV g u 4) (evalIneqUV g u 5)) (evalIneqUV g u 6))

def evalIneqG (g : Graph7) : Nat × Nat :=
  let eCnt : Nat := 2 * (g.e01 + g.e02 + g.e03 + g.e04 + g.e05 + g.e06 + g.e12 + g.e13 + g.e14 + g.e15 + g.e16 + g.e23 + g.e24 + g.e25 + g.e26 + g.e34 + g.e35 + g.e36 + g.e45 + g.e46 + g.e56)
  let rhoTerm : Nat × Nat := (W_rho1_nat * 1200000 * eCnt, W_rho1_nat * 10523520)
  let rest := addPN (addPN (addPN (evalIneqU g 0) (evalIneqU g 1)) (addPN (evalIneqU g 2) (evalIneqU g 3)))
                    (addPN (addPN (evalIneqU g 4) (evalIneqU g 5)) (evalIneqU g 6))
  addPN rhoTerm rest

def evalCertG (g : Graph7) : Nat × Nat :=
  addPN (evalIneqG g) (addPN (evalSosBlk0G g) (evalSosBlk123G g))

def checkCertOne (idx : Nat) : Bool :=
  let (pos, neg) := evalCertG (canonG7 idx)
  (pos + CERT_MARGIN_NAT) ≤ neg

def checkCertRange (start count : Nat) : Bool :=
  (List.range count).all fun off => checkCertOne (start + off)

end Erdos128
