module
public import ZF187.Machine.Decoder.Sites

open M187.Sites M187.FiniteChecks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
public theorem M187.Sites.checked12 : blockCheck 3072 256 = true :=
  check_block siteCheck 3072 256
