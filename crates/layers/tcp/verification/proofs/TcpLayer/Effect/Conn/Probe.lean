import FictionetLayerTcp.Groups.conn_Probe

/-! # Whether a probe is owed can be decided -/

open fictionet_layer_tcp

deriving instance DecidableEq for conn.Probe
