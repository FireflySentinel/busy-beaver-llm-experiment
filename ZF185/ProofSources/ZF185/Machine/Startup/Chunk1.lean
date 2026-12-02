module
public import ZF185.Machine.Startup.Checkpoints

namespace M185.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk1 : packedRun 8395 (0,0,0) = some checkpoint1 := by
  decide +kernel

end M185.Startup
