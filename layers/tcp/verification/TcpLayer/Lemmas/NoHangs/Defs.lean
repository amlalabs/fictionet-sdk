import FictionetLayerTcp

/-! # TCP's bound on silent moves at one time

`tcpTicks mem s`, the bound `tcp_no_hangs` (`Top/NoHangs.lean`) states,
from the arenas of the host `s`: `rowCount mem s * (2 ^ 32 + 64) +
2 * owedPlaces mem s + 1`.

* Per row: its octets refused one segment at a time, at most twice its
  largest flight (SND.MAX - SND.UNA is at most `2 ^ 30 + 2`, RFC 7323
  section 2.3: resends below SND.MAX, then new text up to SND.UNA plus a
  flight), its control segments (SYN, FIN, ACK, keep-alive, probe) and one
  deferral.
* Per owed place: its reset refused, and the head deferred.

A bound in the send buffers' sizes would be false as typed: a row's buffer is
only at least the layout's (`row_fits`), and `seat` installs any such row.
`layers/tcp/tests/suite/no_hangs.rs` (`no_hangs_large_flight_refused`) shows 44
refused segments at one time from one 64 KiB flight, so no constant per row
bounds them.

`rowCount mem s` is the Rows `count` of `s.rows`; `owedPlaces mem s` the
length of the owed arena as `as_ref` reads it. Both are 0 when the read
fails, which the storage laws rule out. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

open Classical in
/-- The places of the host's row table: the Rows `count` of `s.rows`. -/
noncomputable def rowCount (s : Tcp M Bf Rn Rw Ow) : Nat :=
  if h : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n then
    (Classical.choose h).val
  else 0

open Classical in
/-- The places of the host's owed arena: the length of `s.owed` as `as_ref` reads it. -/
noncomputable def owedPlaces (s : Tcp M Bf Rn Rw Ow) : Nat :=
  if h : ∃ v, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok v then
    (Classical.choose h).length
  else 0

/-- **TCP's bound on silent moves at one time.** -/
noncomputable def tcpTicks (s : Tcp M Bf Rn Rw Ow) : Nat :=
  rowCount mem s * (2 ^ 32 + 64) + 2 * owedPlaces mem s + 1

/-- The arena counts of `s` are those of `s₁`. -/
def Fixed (s₁ s : Tcp M Bf Rn Rw Ow) : Prop :=
  rowCount mem s = rowCount mem s₁ ∧ owedPlaces mem s = owedPlaces mem s₁

theorem rowCount_of_eq {s : Tcp M Bf Rn Rw Ow} {n : Usize}
    (h : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n) :
    rowCount mem s = n.val := by
  have hex : ∃ m, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok m :=
    ⟨n, h⟩
  unfold rowCount
  simp only [hex, ↓reduceDIte]
  have := (Classical.choose_spec hex).symm.trans h
  rw [ok.injEq] at this
  rw [this]

theorem owedPlaces_of_eq {s : Tcp M Bf Rn Rw Ow} {v : Slice fictionet_layer_tcp.Owed}
    (h : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok v) :
    owedPlaces mem s = v.length := by
  have hex : ∃ w, mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed = ok w := ⟨v, h⟩
  unfold owedPlaces
  simp only [hex, ↓reduceDIte]
  have := (Classical.choose_spec hex).symm.trans h
  rw [ok.injEq] at this
  rw [this]

/-- A state with the counts of `s₁` has the ticks of `s₁`. -/
theorem tcpTicks_of_fixed {s₁ s : Tcp M Bf Rn Rw Ow} (h : Fixed mem s₁ s) :
    tcpTicks mem s = tcpTicks mem s₁ := by
  unfold tcpTicks; rw [h.1, h.2]

end TcpLayerNoHangs
