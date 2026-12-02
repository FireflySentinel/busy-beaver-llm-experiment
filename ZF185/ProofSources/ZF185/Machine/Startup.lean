module
public import ZF185.Machine.Startup.Chunk1
public import ZF185.Machine.Startup.Chunk2
public import ZF185.Machine.Startup.Chunk3
public import ZF185.Machine.Startup.Chunk4
public import ZF185.Machine.Startup.Chunk5
public import ZF185.Machine.Startup.Chunk6
public import ZF185.Machine.Startup.Chunk7
public import ZF185.Machine.Startup.Chunk8

@[expose] public section

namespace M185.Startup
open BinaryTape

private theorem join {m n : Nat} {a b c : Packed}
    (first : packedRun m a = some b) (second : packedRun n b = some c) :
    packedRun (m+n) a = some c := by
  rw [packedRun_add, first]
  exact second

set_option maxRecDepth 40000

/-- Exact run from the blank tape through all 8 checked intervals (67,158 steps). -/
theorem startup_exact : run literal 67158 (zc 0 [] []) = some (unpack checkpoint8) := by
  have replay := join (join (join (join (join (join (join (chunk1) chunk2) chunk3) chunk4) chunk5) chunk6) chunk7) chunk8
  exact checkedBlankRun (n := 67158) (final := checkpoint8) replay

end M185.Startup
