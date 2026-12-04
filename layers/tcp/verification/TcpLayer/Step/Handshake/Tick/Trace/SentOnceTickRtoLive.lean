import TcpProtoSpec.SendStream
import RfcFormTcpHost
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Handshake.Tick.Trace.EndpointTraceUntimedTickRtoR1On

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeTickTrace

/-! ## `RowMatchesInc` trace-update equations for live RTO suffixes -/

theorem proj_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    proj (tr ++ k.suffix M t) = proj tr := by
  rcases hk with rfl | rfl | rfl <;> exact tickKind_proj tr t _

theorem lastCall_tick_rto_live {M α : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) (f : UserCall → Option α) :
    lastCall (tr ++ k.suffix M t) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.filterMap_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix]

theorem sendStream_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    sendStream (tr ++ k.suffix M t) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix]

theorem receivedStream_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    receivedStream (tr ++ k.suffix M t) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix]

theorem written_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    written (tr ++ k.suffix M t) = written tr := by
  unfold written; rw [sendStream_tick_rto_live tr t k hk]

theorem sentNew_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    sentNew a (tr ++ k.suffix M t) = sentNew a tr := by
  unfold sentNew
  rw [prefixes_append, List.map_append, List.sum_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, prefixes, prefixesAux]

theorem reducedThisWindow_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    reducedThisWindow a (tr ++ k.suffix M t) = true := by
  have hlast : lastReductionOffset a (tr ++ k.suffix M t) = some (sentNew a tr) := by
    unfold lastReductionOffset
    rw [prefixes_append, List.foldl_append]
    rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, prefixes, prefixesAux]
  unfold reducedThisWindow
  rw [hlast, sentNew_tick_rto_live a tr t k hk]
  simp

theorem connectionLive_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M))
    (reopened : Bool) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    connectionLive a (tr ++ k.suffix M t) reopened = connectionLive a tr reopened := by
  unfold connectionLive
  rw [proj_tick_rto_live tr t k hk, List.any_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, Entry.openCall]

theorem any_closeCall_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    (tr ++ k.suffix M t).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, Entry.closeCall]

theorem any_abortCall_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    (tr ++ k.suffix M t).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]
  rcases hk with rfl | rfl | rfl <;> simp [TickKind.suffix, Entry.abortCall]

theorem listening_tick_rto_live {M : Type} (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) :
    listening (tr ++ k.suffix M t) = listening tr := by
  unfold listening
  rw [lastCall_tick_rto_live tr t k hk, proj_tick_rto_live tr t k hk]

theorem sentOnce_tick_rto_live {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat) (k : TickKind)
    (_hk : k = .rtoOnly ∨ k = .rtoR1Off ∨ k = .rtoR1On) {i : Nat} (hi : i < tr.length) (s : Tx) :
    sentOnce a (tr ++ k.suffix M t) i s ↔ sentOnce a tr i s := by
  have hmisc := tickKind_not_mem_misc (M := M) t k
  unfold sentOnce
  constructor
  · intro h j hj hne z m hzj hss y hocc hout
    exact h j (by rw [List.length_append]; omega) hne z m (by rwa [getElem?_append_lt hj])
      (by rwa [take_append_le tr _ (by omega)]) y hocc
      (fun l hl1 hl2 => by rw [take_append_le tr _ (by omega)]; exact hout l hl1 hl2)
  · intro h j _ hne z m hzj hss y hocc hout
    have hjlt := lt_of_getElem?_append_not_mem hzj (hmisc.1 z m)
    rw [getElem?_append_lt hjlt] at hzj
    rw [take_append_le tr _ (by omega)] at hss
    exact h j hjlt hne z m hzj hss y hocc (fun l hl1 hl2 => by
      have := hout l hl1 hl2
      rwa [take_append_le tr _ (by omega)] at this)

end TcpLayerTopHandshakeTickTrace
