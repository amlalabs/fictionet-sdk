import LinkLayer.Effect.Nd.DrawFrom
import LinkLayer.Inv.State.Memory

/-! # What holds of the link in every state the stack's calls reach

`LinkReady` holds on either medium, at any device MTU and receive limit. It
speaks of the link alone, not of its caller's clock. The ARP table's part is
`LinkLayerArp.neighbourReadyKeeper` (`Lemmas/Arp/Table.lean`). -/

open Aeneas Aeneas.Std
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerReady

/-- The link between two calls. -/
structure LinkReady (s : ArrayLink) : Prop where
  /-- The table has four rows. -/
  own_len : s.nd.own_len.val ≤ 4
  /-- No two held rows have one address. -/
  own_distinct : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup
  /-- `Nd::new` sets the number of solicitations of an address test, and nothing writes it later
  (RFC 4862 section 5.1, `DupAddrDetectTransmits`). -/
  dad_transmits : s.nd.dad_transmits = 1#u8
  owed_start : s.owed_start.val < 8
  owed_len : s.owed_len.val ≤ 8
  owed_up_start : s.owed_up_start.val < 32
  owed_up_len : s.owed_up_len.val ≤ 32
  /-- `Arenas::fit` leaves sixteen of the 32 places to the notices of failed lookups. -/
  upward_notices : s.upward_notices.val ≤ 16
  random : LinkEffect.Nd.StreamOk s.nd.random
  nonces : LinkEffect.Nd.StreamOk s.nd.nonces
  /-- Zero in a Router Advertisement leaves RetransTimer as it is (RFC 4861 section 6.3.4). -/
  retrans : 0 < s.nd.retrans_ms.val

/-- The parts `LinkReady` reads. -/
def readyParts (s : ArrayLink) :=
  (s.nd.own, s.nd.own_len, s.nd.dad_transmits, s.owed_start, s.owed_len, s.owed_up_start, s.owed_up_len,
    s.upward_notices, s.nd.random, s.nd.nonces, s.nd.retrans_ms)

/-- A change to parts `LinkReady` does not read. -/
theorem LinkReady.unread {a b : ArrayLink} (ready : LinkReady a)
    (same : readyParts b = readyParts a := by exact rfl) : LinkReady b := by
  simp only [readyParts, Prod.mk.injEq] at same
  obtain ⟨own, own_len, dad, start, len, upStart, upLen, notices, random, nonces, retrans⟩ := same
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [own_len]; exact ready.own_len
  · rw [own, own_len]; exact ready.own_distinct
  · rw [dad]; exact ready.dad_transmits
  · rw [start]; exact ready.owed_start
  · rw [len]; exact ready.owed_len
  · rw [upStart]; exact ready.owed_up_start
  · rw [upLen]; exact ready.owed_up_len
  · rw [notices]; exact ready.upward_notices
  · rw [random]; exact ready.random
  · rw [nonces]; exact ready.nonces
  · rw [retrans]; exact ready.retrans

/-- Rows written without a change to their addresses. -/
theorem LinkReady.rows {a b : ArrayLink} (ready : LinkReady a)
    (rows : b.nd.own.val.map nd.Own.address = a.nd.own.val.map nd.Own.address)
    (rest : readyParts { b with nd := { b.nd with own := a.nd.own } } = readyParts a) : LinkReady b := by
  have mid := ready.unread rest
  have len : b.nd.own_len = a.nd.own_len := congrArg (·.2.1) rest
  have distinct : ((b.nd.own.val.take b.nd.own_len.val).map nd.Own.address).Nodup := by
    rw [List.map_take, len, rows, ← List.map_take]
    exact ready.own_distinct
  exact { mid with own_distinct := distinct }

end LinkLayerReady
