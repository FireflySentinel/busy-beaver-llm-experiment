module
public import ZF189.Machine.Decoder.Sites

open M189.Sites M189.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M189.Sites.checked06 : blockCheck 1536 256 = true :=
  check_block siteCheck 1536 256
