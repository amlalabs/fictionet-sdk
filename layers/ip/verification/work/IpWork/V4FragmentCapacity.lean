import CoreProofs.Lemmas.CountedBound
import FictionetLayerIpCounted.reasm_Reassembly_ends
import FictionetLayerIpCounted.reasm_Reassembly_mark_ecn

/-! # Work of stored record updates -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.reasm.Reassembly.ends
counted_work fictionet_layer_ip.Counted.reasm.Reassembly.mark_ecn
