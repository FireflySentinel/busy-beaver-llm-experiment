module
public import ZF189.Machine.Decoder.Sites

open M189.Sites M189.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M189.Sites.checked12 : blockCheck 3072 256 = true :=
  check_block siteCheck 3072 256
