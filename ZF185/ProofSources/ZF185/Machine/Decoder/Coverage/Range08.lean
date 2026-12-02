module
public import ZF185.Machine.Decoder.Sites

open M185.Sites M185.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M185.Sites.checked08 : blockCheck 2048 256 = true :=
  check_block siteCheck 2048 256
