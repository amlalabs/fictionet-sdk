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

variable {lm : _root_.Link.Calls.LinkMemory}

/-- The link between two calls. -/
structure LinkReady (s : lm.State) : Prop where
  /-- The table has four rows. -/
  own_len : s.nd.own_len.val ≤ 4
  /-- No two held rows have one address. -/
  own_distinct : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup
  /-- `Nd::new` sets the number of solicitations of an address test, and nothing writes it later
  (RFC 4862 section 5.1, `DupAddrDetectTransmits`). -/
  dad_transmits : s.nd.dad_transmits = 1#u8
  owed_start : s.owed_start.val < 8
  owed_len : s.owed_len.val ≤ 8
  owed_up_start : s.owed_up_start.val < s.owed_up.val.length
  owed_up_len : s.owed_up_len.val ≤ s.owed_up.val.length
  enough_places : EnoughPlaces s
  random : LinkEffect.Nd.StreamOk s.nd.random
  nonces : LinkEffect.Nd.StreamOk s.nd.nonces
  /-- Zero in a Router Advertisement leaves RetransTimer as it is (RFC 4861 section 6.3.4). -/
  retrans : 0 < s.nd.retrans_ms.val

/-- The parts `LinkReady` reads. -/
def readyParts (s : lm.State) :=
  (s.nd.own, s.nd.own_len, s.nd.dad_transmits, s.owed_start, s.owed_len, s.owed_up_start, s.owed_up_len,
    s.upward_notices, s.nd.random, s.nd.nonces, s.nd.retrans_ms, tablePlaces s)

/-- A change to parts `LinkReady` does not read. -/
theorem LinkReady.unread {a b : lm.State} (ready : LinkReady a)
    (same : readyParts b = readyParts a := by exact rfl) : LinkReady b := by
  simp only [readyParts, Prod.mk.injEq] at same
  obtain ⟨own, own_len, dad, start, len, upStart, upLen, notices, random, nonces, retrans, places⟩ := same
  have upPlaces : b.owed_up.val.length = a.owed_up.val.length := (tablePlaces_eq.mp places).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [own_len]; exact ready.own_len
  · rw [own, own_len]; exact ready.own_distinct
  · rw [dad]; exact ready.dad_transmits
  · rw [start]; exact ready.owed_start
  · rw [len]; exact ready.owed_len
  · rw [upStart, upPlaces]; exact ready.owed_up_start
  · rw [upLen, upPlaces]; exact ready.owed_up_len
  · exact ready.enough_places.same places notices
  · rw [random]; exact ready.random
  · rw [nonces]; exact ready.nonces
  · rw [retrans]; exact ready.retrans

/-- A step that writes rows of the ARP table or notices, and no other part `LinkReady` reads. -/
theorem LinkReady.table {a b : lm.State} (ready : LinkReady a) (places : tablePlaces b = tablePlaces a)
    (rest : readyParts { b with neighbours := a.neighbours, owed_up := a.owed_up } = readyParts a := by exact rfl) :
    LinkReady b :=
  ready.unread (by simp only [readyParts, Prod.mk.injEq] at rest ⊢; simp only [rest, places, and_self])

/-- Rows written without a change to their addresses. -/
theorem LinkReady.rows {a b : lm.State} (ready : LinkReady a)
    (rows : b.nd.own.val.map nd.Own.address = a.nd.own.val.map nd.Own.address)
    (rest : readyParts { b with nd := { b.nd with own := a.nd.own } } = readyParts a) : LinkReady b := by
  have mid := ready.unread rest
  have len : b.nd.own_len = a.nd.own_len := congrArg (·.2.1) rest
  have distinct : ((b.nd.own.val.take b.nd.own_len.val).map nd.Own.address).Nodup := by
    rw [List.map_take, len, rows, ← List.map_take]
    exact ready.own_distinct
  exact { mid with own_distinct := distinct, enough_places := mid.enough_places.same rfl }

end LinkLayerReady
