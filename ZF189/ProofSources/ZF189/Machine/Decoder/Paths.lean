module
public import ZF189.Machine.Decoder.SourceData
public import Mathlib.Data.Nat.Bits

@[expose] public section
namespace M189.Paths
open RegisterMachine.Source

def siteCount : Nat := 3395

def entry (i : Nat) : Entry := (pages.getD (i / 64) []).getD (i % 64) (0, none)

def fpath (i : Nat) : List Bool := (entry i).1.bits.dropLast

def program (i : Nat) : Option Instruction := (entry i).2

end M189.Paths
