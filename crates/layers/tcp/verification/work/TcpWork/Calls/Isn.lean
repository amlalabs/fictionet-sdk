import FictionetLayerTcpCounted.ISN_TICK_MICROS
import CoreWork.EndpointsIsnHash

/-! # The work of `isn`

The two ends' addresses read and hashed with the key (`isn_hash`), and the
clock added: the same bound for every input. -/

counted_work fictionet_layer_tcp.Counted.isn
