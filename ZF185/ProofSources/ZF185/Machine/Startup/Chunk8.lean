module
public import ZF185.Machine.Startup.Checkpoints

namespace M185.Startup

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
public theorem chunk8 : packedRun 8394 checkpoint7 = some checkpoint8 := by
  decide +kernel

end M185.Startup
