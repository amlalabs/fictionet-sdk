import FictionetLayerTcp
import TcpLayer.Lemmas.Timers.Burst.Lex6Le

/-! # TCP's bound on silent moves at one time

`tcpTicks mem s`, the bound `tcp_no_hangs` (`Top/NoHangs.lean`) states,
from the arenas of the host `s`: `rowsTicks mem s + 2 * owedPlaces mem s +
1`, with `rowsTicks` the sum over the rows of `rowTicks cap = 3 * cap + 93`,
`cap` the row's send buffer's capacity.

* Per row: its octets refused one segment at a time (the smallest send MSS a
  row reaches is one octet: this end's own device MTU of 41, `send_mss_for`;
  a peer's MSS option and a path count at least `MIN_SEND_MSS`, 48), each of the cursor with a retransmission timeout due, the
  lost segments to resend and the path repair at most its largest flight
  `cap + 2` (SND.MAX is within the send buffer's octets and one each for the
  SYN and the FIN, `send_max_le_buf`); its timers, probe and reset bits, its
  control segments (SYN, FIN, ACK, keep-alive) and one deferral: 93.
* Per owed place: its reset refused, and the head deferred.

A row's send buffer keeps its storage through every call (`Effect/SendStore`),
so the related states have the capacities of `s₁` (`Fixed`).
`layers/tcp/tests/suite/no_hangs.rs` (`no_hangs_smallest_mss_refused`) refuses
a whole flight at a send MSS of 48 (a peer's MSS option of 1, a path MTU of
68) and of 1 (a device MTU of 41) for send buffers of 64 KiB and 1 MiB,
within `rowTicks`.

`rowCount mem s` is the Rows `count` of `s.rows`; `owedPlaces mem s` the
length of the owed arena as `as_ref` reads it; `bufLen mem b` the length of
the buffer `b` as `as_ref` reads it. Each is 0 when the read fails, which the
storage laws rule out. -/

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

open Classical in
/-- The length of the buffer `b` as `as_ref` reads it. -/
noncomputable def bufLen (b : Bf) : Nat :=
  if h : ∃ v, mem.coreconvertAsRefSelf_BufferSliceU8Inst.as_ref b = ok v then
    (Classical.choose h).length
  else 0

/-- One row's share of `tcpTicks`, from the capacity `cap` of its send
buffer: three times its largest flight `cap + 2`, and 87. -/
def rowTicks (cap : Nat) : Nat := 3 * cap + 93

/-- A row's share of `tcpTicks`: `rowTicks` of its send buffer's capacity. -/
noncomputable def capTicks (r : conn.Conn Bf Rn) : Nat :=
  rowTicks (bufLen mem r.send_buffer.storage)

/-- The rows' share of `tcpTicks`. -/
noncomputable def rowsTicks (s : Tcp M Bf Rn Rw Ow) : Nat :=
  TcpLayerTopTimersBurst.sumRows mem s.rows (capTicks mem)

/-- **TCP's bound on silent moves at one time.** -/
noncomputable def tcpTicks (s : Tcp M Bf Rn Rw Ow) : Nat :=
  rowsTicks mem s + 2 * owedPlaces mem s + 1

/-- The arena counts and the rows' send buffer capacities of `s` are those
of `s₁`. -/
structure Fixed (s₁ s : Tcp M Bf Rn Rw Ow) : Prop where
  rows : rowCount mem s = rowCount mem s₁
  owed : owedPlaces mem s = owedPlaces mem s₁
  ticks : rowsTicks mem s = rowsTicks mem s₁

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
  unfold tcpTicks; rw [h.owed, h.ticks]

end TcpLayerNoHangs
