module
public import ZF189.Machine.Startup.Chunk1
public import ZF189.Machine.Startup.Chunk2

@[expose] public section

namespace M189.Startup
open BinaryTape

private theorem join {m n : Nat} {a b c : Packed}
    (first : packedRun m a = some b) (second : packedRun n b = some c) :
    packedRun (m+n) a = some c := by
  rw [packedRun_add, first]
  exact second

set_option maxRecDepth 40000

/-- Exact run from the blank tape through both checked intervals (15,902 steps). -/
theorem startup_exact : run literal 15902 (zc 0 [] []) = some (unpack checkpoint2) := by
  have replay := join chunk1 chunk2
  exact checkedBlankRun (n := 15902) (final := checkpoint2) replay

end M189.Startup
