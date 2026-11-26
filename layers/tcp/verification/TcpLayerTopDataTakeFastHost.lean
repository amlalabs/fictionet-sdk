import TcpLayerTopDataTakeFastRow
import TcpLayerTopDataGeneralGoHost
import TcpLayerTopDataGeneralDefs
import TcpLayerTopHandshakeArriveDiscarded

/-! # `Tcp::take`'s folded-checksum branch from the host (`TcpLayerTopDataTakeFastHost`)

`Tcp::take` (layers/tcp/src/lib.rs) takes a header-predicted branch for an
ESTABLISHED row: it reads the header words itself, copies the payload into
the ring's free room while it folds the octets into the checksum, and writes
the row only when the checksum checks. Every other segment goes to
`take_general`, which decodes the octets, ticks the row and hands the
segment to `Conn::arrive_open`.

* `tick_row_for_take_lag`: `tick_row_for_take` on an ESTABLISHED row with
  no timer due at the call's clock and no TIME-WAIT expiry pending moves the
  row's clock to the call's and writes it back.
* `take_general_open_run`: what `take_general` answers for a decoded
  segment that selects such a row and that `arrive_open_with` hands to
  `arrive_open` comes from `arrive_open`'s run on the row at the call's
  clock: with no reply, the row it answers is written back and the host owes
  reports when the row does.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataTakeFastHost

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec)

/-- `tick_row_for_take` on an ESTABLISHED row with no timer due at `now1`
and no TIME-WAIT expiry pending: the row, its clock moved to `now1` when it
was behind, is written back, and the host owes reports and negative advice
when the row does. -/
theorem tick_row_for_take_lag {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (row : conn.Conn Bf Rn) (now1 : U64)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hest : row.state = .Established)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.reopen.tw_at_far = false) :
    ∃ rows2, Tcp.tick_row_for_take mem s at_ now1 =
        ok (false, { s with
          rows := rows2
          reports_owed := s.reports_owed || row.reports.pending
          advice_owed := s.advice_owed || row.retrans.negative_advice_owed }) ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows2 =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows ∧
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 at_ =
        ok (some { row with now := if now1 > row.now then now1 else row.now }) ∧
      ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
  obtain ⟨o, back, hrow_r, hmut_r⟩ := laws.rows.1 s.rows at_
  rw [hrow] at hrow_r; obtain rfl := ok_inj hrow_r
  set c1 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now }
  obtain ⟨hcnt, hread⟩ := laws.rows.2.1 s.rows at_ row back hmut_r c1
  refine ⟨back (some c1), ?_, hcnt, by rw [hread]; simp, fun j hj => by
    rw [hread j]; simp [hj]⟩
  have hrw : ({ row with state := conn.State.Established, now := if now1 > row.now then now1 else row.now } : conn.Conn Bf Rn) = c1 := by
    rw [← hest]
  have hc1st : c1.state = .Established := hest
  have hc1p : c1.reports.pending = row.reports.pending := rfl
  have hc1a : c1.retrans.negative_advice_owed = row.retrans.negative_advice_owed := rfl
  unfold Tcp.tick_row_for_take
  rw [hmut_r, bind_ok]
  simp only [hest, bind_ok, uncurry_apply_pair, TcpLayerTopDataTick.seq_reached_spec, hquiet, hfar,
    Bool.false_eq_true, Bool.and_false, ↓reduceIte, TcpLayerTopDataTakeFastRow.ite_ok]
  rw [hrw]
  cases hp : row.reports.pending <;> cases ha : row.retrans.negative_advice_owed <;>
    simp only [Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]

/-- `take_general` on a decoded segment without SYN or SACK blocks that
selects an ESTABLISHED row with no timer due and no TIME-WAIT expiry pending,
at the host's clock, without a CE mark: its answer comes from `arrive_open`
on the row at the call's clock. With no reply, that row is written back, the
arrival is the row's, and the host owes reports when the row did or does,
and negative advice when the row did. -/
theorem take_general_open_run {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s1 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (now1 : U64) (d : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (at_ : Usize) (row : conn.Conn Bf Rn) (arr : Arrived) (sg : Tcp M Bf Rn Rw Ow)
    (hclk : s1.clock = now1)
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok d))
    (hsg : arrive.seg_of d (Slice.len bytes) = ok seg)
    (hsyn : (seg.flags &&& arrive.SYN) = 0#u8)
    (hfind : Tcp.find_for mem s1 net d.fields.source_port d.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s1 at_ row) (hest : row.state = .Established)
    (hquiet : ((row.timers.wake <= now1) && (row.timers.wake < seq.FAR)) = false)
    (hfar : row.reopen.tw_at_far = false)
    (hsack : d.options.sack_len = 0#u8)
    (htg : Tcp.take_general mem s1 net bytes sy false now1 = ok (arr, sg)) :
    ∃ rep X, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := if now1 > row.now then now1 else row.now } seg bytes = ok (rep, X) ∧
      (rep = .None → arr = .Row at_ ∧ ∃ rows2,
        sg = { s1 with
          rows := rows2
          reports_owed := s1.reports_owed || row.reports.pending || X.reports.pending
          advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows2 =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 at_ = ok (some X) ∧
        ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row rows2 j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j) := by
  have hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows at_ = ok (some row) := by
    obtain ⟨-, -, -, h⟩ := hslot; exact h
  set c1 : conn.Conn Bf Rn := { row with now := if now1 > row.now then now1 else row.now } with hc1
  have hc1st : c1.state = .Established := hest
  obtain ⟨rows2, htick, hcnt2, hread2at, hread2⟩ :=
    tick_row_for_take_lag mem laws s1 at_ row now1 hrow hest hquiet hfar
  set s2 : Tcp M Bf Rn Rw Ow := { s1 with
    rows := rows2
    reports_owed := s1.reports_owed || row.reports.pending
    advice_owed := s1.advice_owed || row.retrans.negative_advice_owed } with hs2
  have hslot2 : SlotSome mem s2 at_ c1 := by
    obtain ⟨n, hn, hlt, -⟩ := hslot
    exact ⟨n, by show mem.fictionet_corelayerRowsSelf_RowsConnInst.count rows2 = ok n; rw [hcnt2]; exact hn,
      hlt, hread2at⟩
  have hwo := TcpLayerTopDataTick.row_would_owe_reset_open_data_spec mem s2 at_ c1 seg hslot2
    (by rw [hc1st]; trivial)
  obtain ⟨o3, back2, hrow_r, hmut_r⟩ := laws.rows.1 rows2 at_
  rw [hread2at] at hrow_r; obtain rfl := ok_inj hrow_r
  have hsc : Tcp.step_clock mem s1 now1 = ok (now1, s1) := by
    rw [TcpLayerTopDataTake.tcp_step_clock_spec]
    have hng : ¬ (now1 > now1) := Nat.lt_irrefl _
    simp only [hclk, hng, ↓reduceIte]
  have hign : syn_ignored seg.flags sy net = ok false := by
    unfold syn_ignored
    rw [TcpLayerTopDataArriveText.arrive_has_spec, bind_ok]
    simp [hsyn]
  -- `arrive_row_with` hands the segment to `arrive_open`
  obtain ⟨ends, hends, -, -⟩ := TcpLayerTopDataTake.ends_of_spec net d.fields.source_port
    d.fields.destination_port
  have hrt : TcpLayerTopDataGeneralRowWith.rowTick mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 now1 = ok c1 := by
    unfold TcpLayerTopDataGeneralRowWith.rowTick
    have hq1 : ((c1.timers.wake <= now1) && (c1.timers.wake < seq.FAR)) = false := hquiet
    have hng : ¬ (now1 > c1.now) := by
      show ¬ (now1 > (if now1 > row.now then now1 else row.now))
      by_cases h : now1 > row.now
      · simp only [h, ↓reduceIte]; exact Nat.lt_irrefl _
      · simp only [h, ↓reduceIte, not_false_eq_true]
    simp only [hq1, Bool.false_eq_true, ↓reduceIte, hng]
  have hrw : ∀ key, arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c1 key d seg bytes net
      d.fields.source_port d.fields.destination_port false now1 =
        arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c1 seg bytes := by
    intro key
    rw [TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec _ _ _ _ c1 c1 key d seg bytes
      net _ _ false now1 ends hrt (Or.inr (Or.inl hc1st)) hends,
      TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec _ _ _ _ c1 d seg bytes ends false now1
        (by rw [hc1st]; intro h; cases h)]
    simp [hsack]
  have hcst : ({ c1 with state := conn.State.Established } : conn.Conn Bf Rn) = c1 := by
    rw [← hc1st]
  -- run `take_general`
  unfold Tcp.take_general at htg
  rw [hsc, bind_ok] at htg
  simp only [uncurry_apply_pair, hdec, hsg, hign, bind_ok, Bool.false_eq_true, ↓reduceIte] at htg
  obtain ⟨⟨o, tsp, ecr⟩, hm, htg⟩ := bind_ok_inv htg
  have ho : o = seg.stamps := by
    cases hst : seg.stamps with
    | none => rw [hst] at hm; exact (Prod.mk.inj (ok_inj hm)).1.symm
    | some p => rw [hst] at hm; exact (Prod.mk.inj (ok_inj hm)).1.symm
  simp only [uncurry_apply_pair] at htg
  subst ho
  rw [hfind, bind_ok] at htg
  simp only [] at htg
  rw [htick, bind_ok] at htg
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at htg
  rw [(owedLaw laws).as_ref, bind_ok] at htg
  have hrw' : ∀ key, arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      ({ row with state := conn.State.Established, now := if now1 > row.now then now1 else row.now })
      key d ({ seg with stamps := seg.stamps }) bytes net
      d.fields.source_port d.fields.destination_port false now1 =
        arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c1 seg bytes := fun key => by rw [← hest]; exact hrw key
  split at htg
  all_goals
    try (rw [hwo, bind_ok] at htg; simp only [Bool.false_eq_true, ↓reduceIte] at htg)
    rw [hmut_r, bind_ok] at htg
    simp only [uncurry_apply_pair, hest, bind_ok] at htg
    rw [hrw'] at htg
    obtain ⟨x, hx, htg⟩ := bind_ok_inv htg
    obtain ⟨⟨r1, row1⟩, hr1, hx⟩ := bind_ok_inv hx
    refine ⟨r1, row1, hr1, fun hnone => ?_⟩
    subst hnone
    obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row1 0#u64 0#u64 arrive.RST
    have hxv : ∃ tos' hop', x =
        (back2 (some row1), arrive.Reply.None, row1.reports.pending, tos', hop', false) := by
      simp only [uncurry_apply_pair] at hx
      cases hcs : row1.state <;>
        simp only [hcs, htos, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and] at hx <;>
        exact ⟨_, _, (ok_inj hx).symm⟩
    obtain ⟨tos', hop', rfl⟩ := hxv
    simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, bind_ok] at htg
    obtain ⟨hc3, hrd3⟩ := laws.rows.2.1 rows2 at_ c1 back2 hmut_r row1
    have hrows : mem.fictionet_corelayerRowsSelf_RowsConnInst.count (back2 (some row1)) =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1.rows ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row1)) at_ = ok (some row1) ∧
        ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back2 (some row1)) j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1.rows j :=
      ⟨hc3.trans hcnt2, by rw [hrd3]; simp, fun j hj => by rw [hrd3 j]; simp only [hj, ↓reduceIte]; exact hread2 j hj⟩
    cases hp : row1.reports.pending <;>
      simp only [hp, Bool.false_eq_true, ↓reduceIte, bind_ok] at htg <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htg) <;>
      refine ⟨rfl, back2 (some row1), ?_, hrows⟩ <;>
      simp only [hs2, Bool.or_false, Bool.or_true]

end TcpLayerTopDataTakeFastHost
