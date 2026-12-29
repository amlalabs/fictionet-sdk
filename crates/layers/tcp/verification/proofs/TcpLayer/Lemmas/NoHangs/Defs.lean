import FictionetLayerTcp
import TcpLayer.Lemmas.Sack.TablePlaces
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

A row's send buffer keeps its storage through every call (`Effect/RowKept`),
so the related states have the capacities of `s₁` (`Fixed`).
`crates/layers/tcp/tests/suite/no_hangs.rs` (`no_hangs_smallest_mss_refused`) refuses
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

/-- The send MSS a row can lose to size refusals at one time. A size refusal
that lowers a row's send MSS drops the prepared segment, and the row owes it
again (`Tcp::too_large_chosen`, lib.rs); such refusals one octet at a time make
a silent move for each octet the send MSS falls (`no_hangs.rs`,
`size_refusals_one_octet_at_a_time`). A size refusal acts only on a prepared,
connected row, and there the send MSS and the Timestamps option fit the device
MSS (`RowMatchesInc.device_mss_sync`), at most 65495 octets for a device MTU
in the relation's range (`deviceMss_le_of_range`). -/
def sendMssBudget : Nat := 65495

/-- A row's share of `tcpTicks`: `rowTicks` of its send buffer's capacity, and
the send MSS it can lose (`sendMssBudget`). -/
noncomputable def capTicks (r : conn.Conn Bf Rn) : Nat :=
  rowTicks (bufLen mem r.send_buffer.storage) + sendMssBudget

/-- The rows' share of `tcpTicks`. -/
noncomputable def rowsTicks (s : Tcp M Bf Rn Rw Ow) : Nat :=
  TcpLayerTopTimersBurst.sumRows mem s.rows (capTicks mem)

/-- **TCP's bound on silent moves at one time.** -/
noncomputable def tcpTicks (s : Tcp M Bf Rn Rw Ow) : Nat :=
  rowsTicks mem s + 2 * owedPlaces mem s + 1

/-- What the place `k` of the row table `t` gives `tcpTicks`: `capTicks` of its row, 0 where it
holds none. -/
noncomputable def placeTicks (t : Rw) (k : Nat) : Nat :=
  if k < TcpLayerTopTimersBurst.rowsCount mem t then
    TcpLayerTopTimersBurst.rowVal mem t (capTicks mem) k
  else 0

/-- The arena counts of `s`, and the send buffer capacity and the scoreboard's places of each of its places, are
those of `s₁`. -/
structure Fixed (s₁ s : Tcp M Bf Rn Rw Ow) : Prop where
  rows : rowCount mem s = rowCount mem s₁
  owed : owedPlaces mem s = owedPlaces mem s₁
  ticks : placeTicks mem s.rows = placeTicks mem s₁.rows
  runs : TcpLayerSackInv.tablePlaces mem s.rows = TcpLayerSackInv.tablePlaces mem s₁.rows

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

theorem rowsTicks_of_fixed {s₁ s : Tcp M Bf Rn Rw Ow} (h : Fixed mem s₁ s) :
    rowsTicks mem s = rowsTicks mem s₁ := by
  have count : TcpLayerTopTimersBurst.rowsCount mem s.rows =
      TcpLayerTopTimersBurst.rowsCount mem s₁.rows := h.rows
  unfold rowsTicks TcpLayerTopTimersBurst.sumRows
  rw [count]
  refine congrArg List.sum (List.map_congr_left fun k inside => ?_)
  have inside := List.mem_range.mp inside
  have same := congrFun h.ticks k
  unfold placeTicks at same
  rwa [count, ite_eq_left inside, ite_eq_left inside] at same

/-- A state with the counts of `s₁` has the ticks of `s₁`. -/
theorem tcpTicks_of_fixed {s₁ s : Tcp M Bf Rn Rw Ow} (h : Fixed mem s₁ s) :
    tcpTicks mem s = tcpTicks mem s₁ := by
  unfold tcpTicks; rw [h.owed, rowsTicks_of_fixed mem h]

end TcpLayerNoHangs
