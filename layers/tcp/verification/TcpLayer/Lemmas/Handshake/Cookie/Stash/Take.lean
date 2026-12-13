import TcpLayer.Lemmas.Handshake.Cookie.Stash.Predicted
import TcpLayer.Lemmas.Handshake.Cookie.Stash.Same
import TcpLayer.Lemmas.Flow.TakeByFindFor

/-! # `take` with the cookie MTU stash

`take_cookie_ack` takes an ACK without SYN and RST through `take` with the
device MTU in `cookie_ack_mtu`. `take` is the clock step, then the header
prediction on the row the scan names (`take_by_find_for`, one connection per
segment) and the general path for what it declines. Neither reads the stash
(`take_predicted_stash`), and the general path reads it only to seat a cookie
on a row in LISTEN (`take_general_stash`). So for a segment whose row reads
no MTU (`RowQuiet`), `take` on the host with any MTU in the stash is `take`
on the host, with the stash put on the host it leaves (`take_stash`), and
`take` keeps the stash (`take_stash_of_rowQuiet_one`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (TcpStorageLaws)
open TcpLayerArriveSynMtu (RowQuiet)
open TcpLayerFlow (OneConnection PredictedBranch takeAfterClock scanPredicted afterPredicted)

set_option autoImplicit false

namespace TcpLayerCookieStash

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem writeFiledWay_stash {s out : Tcp M Bf Rn Rw Ow} (m : U32) {at_ bucket way : Usize}
    (h : TcpEffect.writeFiledWay s at_ bucket way = ok out) :
    TcpEffect.writeFiledWay (stash m s) at_ bucket way = ok (stash m out) := by
  generalize hg : TcpEffect.writeFiledWay (stash m s) at_ bucket way = g
  unfold TcpEffect.writeFiledWay at h hg
  dsimp only [stash] at hg
  lock_walk

theorem fileLoopRun_stash {s : Tcp M Bf Rn Rw Ow} (m : U32) {at_ bucket free way : Usize}
    {outcome : TcpEffect.FilingOutcome} {out : Tcp M Bf Rn Rw Ow}
    (run : TcpEffect.FileLoopRun mem s at_ bucket free way outcome out) :
    TcpEffect.FileLoopRun mem (stash m s) at_ bucket free way outcome (stash m out) := by
  induction run with
  | named below read => exact .named below read
  | full past full => exact .full past full
  | placed past space write => exact .placed past space (writeFiledWay_stash m write)
  | more below read different choose advance _ ih =>
    exact .more below read different choose advance ih

/-- `file` writes the flow table and nothing else: it reads past the stash. -/
theorem file_stash {s out : Tcp M Bf Rn Rw Ow} (m : U32) {at_ bucket : Usize}
    (h : Tcp.file mem s at_ bucket = ok out) :
    Tcp.file mem (stash m s) at_ bucket = ok (stash m out) := by
  refine (TcpEffect.file_effect mem (stash m s) at_ bucket).mpr ?_
  cases (TcpEffect.file_effect mem s at_ bucket).mp h with
  | skipped sentinel cast large => exact .skipped sentinel cast large
  | named sentinel way cast small loop =>
    exact .named sentinel way cast small (fileLoopRun_stash mem m loop)
  | full sentinel cast small loop => exact .full sentinel cast small (fileLoopRun_stash mem m loop)
  | placed sentinel way cast small loop =>
    exact .placed sentinel way cast small (fileLoopRun_stash mem m loop)

theorem bind_eq_of_ok {α β : Type} {e : Result α} {f : α → Result β} {x : α} {r : Result β}
    (he : e = ok x) (hf : f x = r) : Aeneas.Std.bind e f = r := by
  rw [he, bind_ok]; exact hf

/-- `find_filed` reads past the stash. -/
theorem find_filed_stash {s : Tcp M Bf Rn Rw Ow} (m : U32) {net : fictionet_proto_tcp.segment.Network}
    {sp dp : U16} {o : Option Usize} (h : Tcp.find_filed mem s net sp dp = ok o) :
    Tcp.find_filed mem (stash m s) net sp dp = ok o := by
  refine (TcpEffect.find_filed_effect mem (stash m s) net sp dp).mpr ?_
  cases (TcpEffect.find_filed_effect mem s net sp dp).mp h with
  | first count read nonempty answer => exact .first count read nonempty answer
  | table count _ read other lookup =>
    exact .table count _ read other ((TcpEffect.find_in_flows_effect mem _ _ _ _ _ _).mpr
      ((TcpEffect.find_in_flows_effect mem _ _ _ _ _ _).mp lookup))

theorem afterPredicted_stash {self1 self2 self3 : Tcp M Bf Rn Rw Ow} (m : U32)
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {at_ : Usize} {taken : Arrived}
    (h : afterPredicted mem self1 net sp dp at_ taken self2 = ok self3) :
    afterPredicted mem (stash m self1) net sp dp at_ taken (stash m self2) = ok (stash m self3) := by
  unfold afterPredicted at h ⊢
  obtain ⟨o, filed, h⟩ := Library.bind_ok_inv h
  rw [find_filed_stash mem m filed, bind_ok]
  cases o with
  | some _ => cases Library.ok_inj h; rfl
  | none =>
    cases taken with
    | Row _ =>
      obtain ⟨bucket, hb, h⟩ := Library.bind_ok_inv h
      simp only [hb, bind_ok]
      exact file_stash mem m h
    | _ => cases Library.ok_inj h; rfl

/-- A segment's row read no MTU at the host's clock on a host that a declined
`take_predicted` left: it holds the same rows. -/
theorem rowQuiet_of_rows {s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {decoded : fictionet_proto_tcp.segment.Decoded} {eff : U64}
    (count : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows)
    (rows : ∀ j, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows j)
    (quiet : RowQuiet mem s1 network decoded eff) : RowQuiet mem s2 network decoded eff := by
  obtain ⟨at0, row, find0, rowAt, rest⟩ := quiet
  exact ⟨at0, row, TcpLayerFindFor.find_for_congr_answers count
    (TcpLayerFindFor.answers_of_rows rows) find0, (rows at0).trans rowAt, rest⟩

/-- The quiet premise of `take_general_stash` on a host whose clock is `now1`. -/
theorem quiet_at_clock {s1 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {now1 : U64} (clock : s1.clock = now1)
    (quiet : ∀ decoded sg, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded now1) :
    ∀ eff x decoded sg, Tcp.step_clock mem s1 now1 = ok (eff, x) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem x network decoded eff := by
  intro eff x decoded sg c d seg
  rw [TcpLayerStepClock.step_clock_at_clock mem clock] at c
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj c)
  exact quiet decoded sg d seg

/-- The header-predicted branch through the scan reads past the stash for a
segment whose row reads no MTU. -/
theorem scanPredicted_stash (laws : TcpStorageLaws mem) {s1 : Tcp M Bf Rn Rw Ow} (m : U32)
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {now1 : U64}
    (clock : s1.clock = now1)
    (quiet : ∀ decoded sg, fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded now1)
    {sp dp : U16} {seq_wire ack_wire w3 w4 : U32} {data_offset header_len : Usize} {flags : U8}
    {window : U16} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (h : scanPredicted mem network bytes syns s1 now1 sp dp seq_wire ack_wire w3 w4 data_offset
      header_len flags window = ok (r, t)) :
    scanPredicted mem network bytes syns (stash m s1) now1 sp dp seq_wire ack_wire w3 w4 data_offset
      header_len flags window = ok (r, stash m t) := by
  generalize hg : scanPredicted mem network bytes syns (stash m s1) now1 sp dp seq_wire ack_wire w3 w4
    data_offset header_len flags window = g
  unfold scanPredicted at h hg
  obtain ⟨o, found, h⟩ := Library.bind_ok_inv h
  rw [find_for_stash, found, bind_ok] at hg
  cases o with
  | none =>
    (try dsimp only at h); (try dsimp only at hg)
    rw [← hg]
    exact take_general_stash mem laws m (quiet_at_clock mem clock quiet) h
  | some at1 =>
    (try dsimp only at h); (try dsimp only at hg)
    obtain ⟨⟨o1, s2⟩, taken, h⟩ := Library.bind_ok_inv h
    rw [take_predicted_stash mem m taken, bind_ok] at hg
    (try dsimp only at h); (try dsimp only at hg)
    cases o1 with
    | none =>
      (try dsimp only at h); (try dsimp only at hg)
      obtain ⟨kept, count, rows⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows mem
        laws.rows s1 at1 bytes seq_wire ack_wire w3 w4 data_offset header_len flags window now1 s2 taken
      have clock2 : s2.clock = now1 := by
        have same := congrArg Tcp.clock kept
        rw [← clock]; exact same
      rw [← hg]
      exact take_general_stash mem laws m (quiet_at_clock mem clock2 (fun decoded sg d seg =>
        rowQuiet_of_rows mem count rows (quiet decoded sg d seg))) h
    | some arrived =>
      (try dsimp only at h); (try dsimp only at hg)
      obtain ⟨s3, after, h⟩ := Library.bind_ok_inv h
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj h
      rw [← hg]
      exact bind_eq_of_ok (afterPredicted_stash mem m after) rfl

/-- `take` after its clock step reads past the stash where its two branches do. -/
theorem takeAfterClock_stash {fast : PredictedBranch M Bf Rn Rw Ow} {s1 : Tcp M Bf Rn Rw Ow}
    (m : U32) {now1 : U64} {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {syns : Syns} {r : Arrived} {t : Tcp M Bf Rn Rw Ow}
    (hfast : ∀ {sp dp : U16} {a b c d : U32} {e f : Usize} {fl : U8} {w : U16} {r : Arrived}
      {t : Tcp M Bf Rn Rw Ow}, fast s1 now1 sp dp a b c d e f fl w = ok (r, t) →
      fast (stash m s1) now1 sp dp a b c d e f fl w = ok (r, stash m t))
    (hgen : ∀ {r : Arrived} {t : Tcp M Bf Rn Rw Ow},
      Tcp.take_general mem s1 network bytes syns false now1 = ok (r, t) →
      Tcp.take_general mem (stash m s1) network bytes syns false now1 = ok (r, stash m t))
    (h : takeAfterClock fast mem s1 now1 network bytes syns = ok (r, t)) :
    takeAfterClock fast mem (stash m s1) now1 network bytes syns = ok (r, stash m t) := by
  generalize hg : takeAfterClock fast mem (stash m s1) now1 network bytes syns = g
  unfold takeAfterClock at h hg
  lock_walk_with (first
    | (rw [hfast h] at hg; subst hg; rfl)
    | (rw [hgen h] at hg; subst hg; rfl))

/-- **`take` reads past the stash** for a segment whose row reads no MTU, with
one connection per segment: on the host with `m` in the stash it answers what
it answers on the host, with the stash put on the host it leaves. -/
theorem take_stash (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {now : U64} {r : Arrived} (m : U32)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (one : ∀ sp dp, OneConnection mem s.rows network sp dp)
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff)
    (h : Tcp.take mem s network bytes syns now = ok (r, s')) :
    Tcp.take mem (stash m s) network bytes syns now = ok (r, stash m s') := by
  rw [TcpLayerFlow.take_by_find_for laws.rows counted network one] at h
  rw [TcpLayerFlow.take_by_find_for (s := stash m s) laws.rows counted network one]
  rw [TcpLayerFlow.takeWith_of_clock _ (TcpLayerStepClock.step_clock_eq mem s now)] at h
  rw [TcpLayerFlow.takeWith_of_clock _ (step_clock_stash mem s m now)]
  have clock := TcpLayerStepClock.stepped_clock s now
  have quiet1 := fun decoded sg d seg =>
    quiet _ _ decoded sg (TcpLayerStepClock.step_clock_eq mem s now) d seg
  exact takeAfterClock_stash mem m (fun hf => scanPredicted_stash mem laws m clock quiet1 hf)
    (fun hg => take_general_stash mem laws m (quiet_at_clock mem clock quiet1) hg) h

/-- **`take` with `m` in the stash, to a row that reads no MTU, is `take`
with the stash put back**, and `take` keeps the stash; with one connection
per segment. -/
theorem take_stash_of_rowQuiet_one (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {network : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns}
    {now : U64} {r : Arrived} (m : U32)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (one : ∀ sp dp, OneConnection mem s.rows network sp dp)
    (quiet : ∀ eff s1 decoded sg, Tcp.step_clock mem s now = ok (eff, s1) →
      fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg → RowQuiet mem s1 network decoded eff)
    (h : Tcp.take mem s network bytes syns now = ok (r, s')) :
    Tcp.take mem (stash m s) network bytes syns now = ok (r, stash m s') ∧
      s'.cookie_ack_mtu = s.cookie_ack_mtu := by
  refine ⟨take_stash mem laws m counted one quiet h, ?_⟩
  have back : Tcp.take mem s network bytes syns now = ok (r, stash s.cookie_ack_mtu s') :=
    take_stash mem laws s.cookie_ack_mtu counted one quiet h
  rw [h] at back
  have same := congrArg (fun p : Arrived × Tcp M Bf Rn Rw Ow => p.2.cookie_ack_mtu)
    (Library.ok_inj back)
  exact same

end TcpLayerCookieStash
