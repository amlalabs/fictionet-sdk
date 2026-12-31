import TcpLayer.Lemmas.Flow.FindFor
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Effect.Tcp.TakeUnfiled
import TcpLayer.Effect.Tcp.TakePredicted
import TcpLayer.Effect.Tcp.File
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeGeneralLooked
import TcpLayer.Effect.Tcp.TakePredictedDeclined
import TcpLayer.Lemmas.Data.Take.Predicted.Decode

/-! # `take` through the scan

`Tcp::take` looks a header-predicted segment's row up in the flow table
(`find_filed`) and, when the table names none, by the scan (`take_unfiled`),
filing the row when the predicted path took the segment. With one connection per
segment the table names the row the scan names (`find_filed_find_for`), so
`take` is: step the clock and, for a segment not marked Congestion Experienced,
read the header words, and for a predicted header
look the row up with `find_for`, run `take_predicted` on it, and hand everything
it declines to `takeGeneral`, as before the table. The one difference is
the host's table after a predicted path answer (`afterPredicted`), which `file` alone
writes (`file_flows`).

`take` hands the general path the clock it stepped and the lookup it made
(`take_general_looked`). On the stepped host the path's own step changes
nothing, and the lookup is the one the path makes for the segment's ports,
since a declined `take_predicted` leaves every row as it was
(`take_predicted_declined_rows`) and the decoded ports are the ones `take` read
(`predicted_seg`). So the general path reads as `takeGeneral` throughout.

* `takeWith fast`: `take` with its header-predicted branch given as `fast`;
  `takeAfterClock` is the part after the clock step (`takeWith_of_clock`).
* `takeAfterClock_marked`: a marked segment takes the general path.
* `take_eq_takeWith`: `take` is `takeWith filedPredicted` (no premise).
* `takeAfterClock_filed_scan`: under one connection per segment, over lawful
  rows with a count, on a stepped host, the two branches agree.
* `take_by_find_for`: under one connection per segment, over lawful rows with
  a count, `take` is `takeWith scanPredicted`.
* `afterPredicted_flows`: `afterPredicted` changes the table and nothing else. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerFindFor (Answers)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerFlow

variable {M Bf Rn Rw Ow : Type}

/-- The header-predicted branch of `take`, given the clock-stepped host, the
clock, and the header words. -/
abbrev PredictedBranch (M Bf Rn Rw Ow : Type) : Type :=
  Tcp M Bf Rn Rw Ow → U64 → U16 → U16 → U32 → U32 → U32 → U32 → Usize → Usize → U8 → U16 →
    Result (Arrived × Tcp M Bf Rn Rw Ow)

/-- `take` after its clock step: the header words, then `fast` for a
header-predicted segment, `takeGeneral` otherwise. -/
def takeAfterClock (fast : PredictedBranch M Bf Rn Rw Ow) (mem : memory.Memory M Bf Rn Rw Ow)
    (self1 : Tcp M Bf Rn Rw Ow) (now1 : U64) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (mtu : U32) : Result (Arrived × Tcp M Bf Rn Rw Ow) := do
  let i := Slice.len bytes
  if !TcpEffect.ceOf traffic && (i >= 20#usize)
  then
    let w0 ← be32 bytes 0#usize
    let i1 ← w0 >>> 16#i32
    let source_port ← lift (UScalar.cast .U16 i1)
    let i2 ← lift (w0 &&& 65535#u32)
    let destination_port ← lift (UScalar.cast .U16 i2)
    let seq_wire ← be32 bytes 4#usize
    let ack_wire ← be32 bytes 8#usize
    let w3 ← be32 bytes 12#usize
    let i3 ← w3 >>> 28#i32
    let data_offset ← lift (UScalar.cast .Usize i3)
    let i4 ← w3 >>> 16#i32
    let i5 ← lift (i4 &&& 255#u32)
    let flags ← lift (UScalar.cast .U8 i5)
    let i6 ← lift (w3 &&& 65535#u32)
    let window ← lift (UScalar.cast .U16 i6)
    let w4 ← be32 bytes 16#usize
    let header_len ← data_offset * 4#usize
    let i7 := Slice.len bytes
    let i8 ← lift (arrive.SYN ||| arrive.RST)
    let i9 ← lift (i8 ||| arrive.FIN)
    let i10 ← lift (i9 ||| arrive.URG)
    let i11 ← lift (i10 ||| arrive.ECE)
    let i12 ← lift (i11 ||| arrive.CWR)
    let i13 ← lift (i12 ||| arrive.ACK)
    let i14 ← lift (flags &&& i13)
    if (((data_offset = 5#usize) || (data_offset = 8#usize)) && (header_len <=
      i7)) && (i14 = arrive.ACK)
    then
      fast self1 now1 source_port destination_port seq_wire ack_wire w3 w4 data_offset
        header_len flags window
    else TcpEffect.takeGeneral mem self1 net bytes syns traffic now1 mtu
  else TcpEffect.takeGeneral mem self1 net bytes syns traffic now1 mtu

/-- `take`, with its header-predicted branch `fast`. -/
def takeWith (fast : PredictedBranch M Bf Rn Rw Ow) (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (syns : Syns) (traffic : U8) (now : U64) (mtu : U32) : Result (Arrived × Tcp M Bf Rn Rw Ow) := do
  let stepped ← Tcp.step_clock mem s now
  takeAfterClock fast mem stepped.2 stepped.1 net bytes syns traffic mtu

/-- The native header-predicted branch: the table, then the scan. -/
def filedPredicted (mem : memory.Memory M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (mtu : U32) : PredictedBranch M Bf Rn Rw Ow :=
  fun self1 now1 source_port destination_port seq_wire ack_wire w3 w4 data_offset header_len
      flags window => do
    let o ← Tcp.find_filed mem self1 net source_port destination_port
    match o with
    | none =>
      Tcp.take_unfiled mem self1 net bytes syns traffic now1 mtu
    | some «at» =>
      let (o1, self2) ←
        Tcp.take_predicted mem self1 «at» bytes seq_wire ack_wire w3 w4 data_offset header_len flags
          window now1
      match o1 with
      | none => Tcp.take_general_looked mem self2 net bytes syns traffic now1 mtu (.Found «at»)
      | some taken => ok (taken, self2)

/-- The host after the predicted path answered `taken` on the row at `at_`: the
row is filed when the table had not named it and the answer is `Row`. -/
def afterPredicted (mem : memory.Memory M Bf Rn Rw Ow) (self1 : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (at_ : Usize) (taken : Arrived)
    (self2 : Tcp M Bf Rn Rw Ow) : Result (Tcp M Bf Rn Rw Ow) := do
  let o ← Tcp.find_filed mem self1 net sp dp
  match o with
  | some _ => ok self2
  | none =>
    match taken with
    | .Row _ => do
      let bucket ← flow_of dp sp
      Tcp.file mem self2 at_ bucket
    | _ => ok self2

/-- The header-predicted branch read through the scan: `find_for`, then
`take_predicted` on the row it names, everything declined to `takeGeneral`. -/
def scanPredicted (mem : memory.Memory M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (mtu : U32) : PredictedBranch M Bf Rn Rw Ow :=
  fun self1 now1 source_port destination_port seq_wire ack_wire w3 w4 data_offset header_len
      flags window => do
    let o ← Tcp.find_for mem self1 net source_port destination_port
    match o with
    | none => TcpEffect.takeGeneral mem self1 net bytes syns traffic now1 mtu
    | some «at» =>
      let (o1, self2) ←
        Tcp.take_predicted mem self1 «at» bytes seq_wire ack_wire w3 w4 data_offset header_len flags
          window now1
      match o1 with
      | none => TcpEffect.takeGeneral mem self2 net bytes syns traffic now1 mtu
      | some taken =>
        let self3 ← afterPredicted mem self1 net source_port destination_port «at» taken self2
        ok (taken, self3)

/-- `take` is `takeWith` of its own header-predicted branch. -/
theorem take_eq_takeWith {mtu : U32} (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64) :
    Tcp.take mem s net bytes syns traffic now mtu =
      takeWith (filedPredicted mem net bytes syns traffic mtu) mem s net bytes syns traffic now mtu := by
  rw [TcpEffect.Tcp.take_eq]
  unfold takeWith takeAfterClock
  rw [TcpLayerStepClock.step_clock_eq, bind_ok, bind_ok]
  simp only [uncurry_apply_pair]
  have unlooked := fun net bytes syns =>
    TcpLayerTakeGeneralLooked.general_unlooked mem (TcpLayerStepClock.stepped s now)
      (TcpLayerStepClock.effNow s now) net bytes syns traffic (mtu := mtu) (TcpLayerStepClock.stepped_clock s now)
  simp only [TcpEffect.takeGeneral, unlooked]
  rfl

/-- `takeWith` once the clock has stepped. -/
theorem takeWith_of_clock {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow} {s s1 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8} {now now1 : U64}
    (fast : PredictedBranch M Bf Rn Rw Ow) (stepped : Tcp.step_clock mem s now = ok (now1, s1)) :
    takeWith fast mem s net bytes syns traffic now mtu = takeAfterClock fast mem s1 now1 net bytes syns traffic mtu := by
  unfold takeWith
  rw [stepped, bind_ok]

/-- A segment marked Congestion Experienced takes the general path. -/
theorem takeAfterClock_marked {mem : memory.Memory M Bf Rn Rw Ow} {s1 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8} {now1 : U64}
    {mtu : U32} (fast : PredictedBranch M Bf Rn Rw Ow) (marked : TcpEffect.ceOf traffic = true) :
    takeAfterClock fast mem s1 now1 net bytes syns traffic mtu =
      TcpEffect.takeGeneral mem s1 net bytes syns traffic now1 mtu := by
  simp [takeAfterClock, marked]

/-- Two branches that agree on the clock-stepped host give the same `takeAfterClock`. -/
theorem takeAfterClock_congr {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow} {s1 : Tcp M Bf Rn Rw Ow}
    {now1 : U64} {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {f g : PredictedBranch M Bf Rn Rw Ow} (same : f s1 now1 = g s1 now1) :
    takeAfterClock f mem s1 now1 net bytes syns traffic mtu = takeAfterClock g mem s1 now1 net bytes syns traffic mtu := by
  unfold takeAfterClock
  rw [same]

/-- Over lawful rows with a count, `find_filed` answers. -/
theorem find_filed_ok {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ o, Tcp.find_filed mem s net sp dp = ok o := by
  obtain ⟨o, lookup⟩ := TcpEffect.find_in_flows_ok mem s count net sp dp laws
  by_cases nonempty : 0#usize < count
  · obtain ⟨read, _, hread, _⟩ := laws.1 s.rows 0#usize
    have answers : ∃ m, Answers mem s.rows net sp dp 0#usize m := by
      cases read with
      | none => exact ⟨.No, .inl ⟨hread, rfl⟩⟩
      | some row =>
        obtain ⟨m, hm⟩ := TcpLayerFindFor.matches_peer_ok row net sp dp
        exact ⟨m, .inr ⟨row, hread, hm⟩⟩
    obtain ⟨m, answer⟩ := answers
    cases m with
    | Connection =>
      exact ⟨_, (TcpEffect.find_filed_effect mem s net sp dp).mpr (.first count counted nonempty answer)⟩
    | Listener =>
      exact ⟨o, (TcpEffect.find_filed_effect mem s net sp dp).mpr
        (.table count o counted (Or.inr ⟨nonempty, .Listener, answer, nofun⟩) lookup)⟩
    | No =>
      exact ⟨o, (TcpEffect.find_filed_effect mem s net sp dp).mpr
        (.table count o counted (Or.inr ⟨nonempty, .No, answer, nofun⟩) lookup)⟩
  · exact ⟨o, (TcpEffect.find_filed_effect mem s net sp dp).mpr
      (.table count o counted (Or.inl nonempty) lookup)⟩

/-- The general path given the row a declined `take_predicted` ran on is
`takeGeneral` on the host it left, when the scan names that row for the
segment's ports. -/
private theorem declined_general {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {s1 s2 : Tcp M Bf Rn Rw Ow} {now1 : U64} {at_ : Usize}
    {w0 seq_wire ack_wire w3 w4 i1 i3 i4 : U32} {header_len : Usize}
    (hw0 : be32 bytes 0#usize = ok w0) (hsq : be32 bytes 4#usize = ok seq_wire)
    (hak : be32 bytes 8#usize = ok ack_wire) (hw3 : be32 bytes 12#usize = ok w3)
    (hi1 : w0 >>> 16#i32 = ok i1) (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hhl : UScalar.cast .Usize i3 * 4#usize = ok header_len)
    (clock : s1.clock = now1)
    (named : Tcp.find_for mem s1 net (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32)) =
      ok (some at_))
    (declined : Tcp.take_predicted mem s1 at_ bytes seq_wire ack_wire w3 w4 (UScalar.cast .Usize i3)
      header_len (UScalar.cast .U8 (i4 &&& 255#u32)) (UScalar.cast .U16 (w3 &&& 65535#u32)) now1 =
      ok (none, s2)) :
    Tcp.take_general_looked mem s2 net bytes syns traffic now1 mtu (.Found at_) =
      TcpEffect.takeGeneral mem s2 net bytes syns traffic now1 mtu := by
  obtain ⟨kept, counted, rows⟩ := TcpLayerTakePredictedDeclined.take_predicted_declined_rows mem laws s1 at_
    bytes seq_wire ack_wire w3 w4 _ header_len _ _ now1 s2 declined
  have clock2 : s2.clock = now1 := by
    have same := congrArg Tcp.clock kept
    rw [← clock]; exact same
  rw [← TcpLayerTakeGeneralLooked.general_unlooked mem s2 now1 net bytes syns traffic clock2]
  refine TcpLayerTakeGeneralLooked.looked_found mem s2 net bytes syns traffic now1 mtu at_ ?_
  intro d decoded
  obtain ⟨hsp, hdp, -⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d decoded w0 seq_wire
    ack_wire w3 i1 i3 i4 header_len hw0 hsq hak hw3 hi1 hi3 hi4 hhl
  rw [hsp, hdp]
  exact TcpLayerFindFor.find_for_congr_rows counted rows named

/-- With one connection per segment, over lawful rows with a count, on a
host whose clock is `now1`, the native branch read at `take`'s header words
is the branch through the scan. -/
private theorem filedPredicted_eq_scanPredicted {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {s1 : Tcp M Bf Rn Rw Ow} {now1 : U64}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n)
    (one : ∀ sp dp, OneConnection mem s1.rows net sp dp) (clock : s1.clock = now1)
    {w0 seq_wire ack_wire w3 w4 i1 i3 i4 : U32} {header_len : Usize}
    (hw0 : be32 bytes 0#usize = ok w0) (hsq : be32 bytes 4#usize = ok seq_wire)
    (hak : be32 bytes 8#usize = ok ack_wire) (hw3 : be32 bytes 12#usize = ok w3)
    (hi1 : w0 >>> 16#i32 = ok i1) (hi3 : w3 >>> 28#i32 = ok i3) (hi4 : w3 >>> 16#i32 = ok i4)
    (hw4 : be32 bytes 16#usize = ok w4)
    (hhl : UScalar.cast .Usize i3 * 4#usize = ok header_len) :
    filedPredicted mem net bytes syns traffic mtu s1 now1 (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32))
        seq_wire ack_wire w3 w4 (UScalar.cast .Usize i3) header_len (UScalar.cast .U8 (i4 &&& 255#u32))
        (UScalar.cast .U16 (w3 &&& 65535#u32)) =
      scanPredicted mem net bytes syns traffic mtu s1 now1 (UScalar.cast .U16 i1) (UScalar.cast .U16 (w0 &&& 65535#u32))
        seq_wire ack_wire w3 w4 (UScalar.cast .Usize i3) header_len (UScalar.cast .U8 (i4 &&& 255#u32))
        (UScalar.cast .U16 (w3 &&& 65535#u32)) := by
  obtain ⟨n, counted⟩ := counted
  obtain ⟨o, filed⟩ := find_filed_ok laws counted net (UScalar.cast .U16 i1)
    (UScalar.cast .U16 (w0 &&& 65535#u32))
  simp only [filedPredicted, scanPredicted]
  cases o with
  | some at_ =>
    have named := find_filed_find_for laws (one _ _) filed
    rw [filed, bind_ok, named, bind_ok]
    refine Library.bind_congr_of_ok (fun p fast => ?_)
    obtain ⟨o1, self2⟩ := p
    cases o1 with
    | none =>
      exact declined_general laws hw0 hsq hak hw3 hi1 hi3 hi4 hhl clock named fast
    | some taken => simp [uncurry_apply_pair, afterPredicted, filed]
  | none =>
    rw [filed, bind_ok, TcpEffect.Tcp.take_unfiled_eq]
    simp only [hw0, hi1, hsq, hak, hw3, hi3, hi4, hw4, hhl, lift, bind_ok]
    refine Library.bind_congr_of_ok (fun o found => ?_)
    cases o with
    | none =>
      rw [← TcpLayerTakeGeneralLooked.general_unlooked mem s1 now1 net bytes syns traffic clock]
      refine TcpLayerTakeGeneralLooked.looked_missing mem s1 net bytes syns traffic now1 mtu ?_
      intro d decoded
      obtain ⟨hsp', hdp', -⟩ := TcpLayerTopDataTakePredictedDecode.predicted_seg net bytes d decoded w0 seq_wire
        ack_wire w3 i1 i3 i4 header_len hw0 hsq hak hw3 hi1 hi3 hi4 hhl
      rw [hsp', hdp']
      exact found
    | some at_ =>
      try dsimp only
      refine Library.bind_congr_of_ok (fun p fast => ?_)
      obtain ⟨o1, self2⟩ := p
      cases o1 with
      | none =>
        exact declined_general laws hw0 hsq hak hw3 hi1 hi3 hi4 hhl clock found fast
      | some taken =>
        cases taken <;> simp [uncurry_apply_pair, afterPredicted, filed, TcpEffect.flow_of_eq]

/-- With one connection per segment, over lawful rows with a count, on a
host whose clock is `now1`, `take` after its clock step through the native
branch is the same through the scan. -/
theorem takeAfterClock_filed_scan {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {traffic : U8}
    {s1 : Tcp M Bf Rn Rw Ow} {now1 : U64}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s1.rows = ok n)
    (one : ∀ sp dp, OneConnection mem s1.rows net sp dp) (clock : s1.clock = now1) :
    takeAfterClock (filedPredicted mem net bytes syns traffic mtu) mem s1 now1 net bytes syns traffic mtu =
      takeAfterClock (scanPredicted mem net bytes syns traffic mtu) mem s1 now1 net bytes syns traffic mtu := by
  have hlift : ∀ {α : Type} (x : α), lift x = ok x := fun _ => rfl
  unfold takeAfterClock
  by_cases long : (!TcpEffect.ceOf traffic && (Slice.len bytes >= 20#usize)) = true
  · simp only [long, ↓reduceIte]
    simp only [hlift, bind_ok]
    refine Library.bind_congr_of_ok (fun w0 hw0 => ?_)
    refine Library.bind_congr_of_ok (fun i1 hi1 => ?_)
    refine Library.bind_congr_of_ok (fun seq_wire hsq => ?_)
    refine Library.bind_congr_of_ok (fun ack_wire hak => ?_)
    refine Library.bind_congr_of_ok (fun w3 hw3 => ?_)
    refine Library.bind_congr_of_ok (fun i3 hi3 => ?_)
    refine Library.bind_congr_of_ok (fun i4 hi4 => ?_)
    refine Library.bind_congr_of_ok (fun w4 hw4 => ?_)
    refine Library.bind_congr_of_ok (fun header_len hhl => ?_)
    congr 1
    exact filedPredicted_eq_scanPredicted laws counted one clock hw0 hsq hak hw3 hi1 hi3 hi4 hw4 hhl
  · simp only [long, ↓reduceIte, Bool.false_eq_true]

/-- `take` through the scan: with one connection per segment, over lawful
rows with a count, `take` is `takeWith scanPredicted`. -/
theorem take_by_find_for {mtu : U32} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (counted : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (net : fictionet_proto_tcp.segment.Network)
    (one : ∀ sp dp, OneConnection mem s.rows net sp dp)
    (bytes : Slice U8) (syns : Syns) (traffic : U8) (now : U64) :
    Tcp.take mem s net bytes syns traffic now mtu =
      takeWith (scanPredicted mem net bytes syns traffic mtu) mem s net bytes syns traffic now mtu := by
  obtain ⟨eff, stepped, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  rw [take_eq_takeWith, takeWith_of_clock _ stepped, takeWith_of_clock _ stepped]
  exact takeAfterClock_filed_scan laws counted one rfl

/-- `afterPredicted` writes the table and nothing else. -/
theorem afterPredicted_flows {mem : memory.Memory M Bf Rn Rw Ow} {self1 self2 self3 : Tcp M Bf Rn Rw Ow}
    {net : fictionet_proto_tcp.segment.Network} {sp dp : U16} {at_ : Usize} {taken : Arrived}
    (after : afterPredicted mem self1 net sp dp at_ taken self2 = ok self3) :
    self3 = { self2 with flows := self3.flows } := by
  unfold afterPredicted at after
  obtain ⟨o, _, after⟩ := Library.bind_ok_inv after
  cases o with
  | some _ => cases Result.ok_injective after; rfl
  | none =>
    cases taken with
    | Row _ =>
      obtain ⟨bucket, _, filed⟩ := Library.bind_ok_inv after
      exact TcpEffect.file_flows_of_run mem self2 at_ bucket filed
    | _ => cases Result.ok_injective after; rfl

/-- Over lawful rows with a count, `afterPredicted` answers. -/
theorem afterPredicted_ok {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {self1 : Tcp M Bf Rn Rw Ow} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok count)
    (self2 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16)
    (at_ : Usize) (taken : Arrived) :
    ∃ self3, afterPredicted mem self1 net sp dp at_ taken self2 = ok self3 := by
  obtain ⟨o, filed⟩ := find_filed_ok laws counted net sp dp
  unfold afterPredicted
  rw [filed, bind_ok]
  cases o with
  | some _ => exact ⟨_, rfl⟩
  | none =>
    cases taken with
    | Row _ =>
      simp only [TcpEffect.flow_of_eq, bind_ok]
      exact TcpEffect.file_ok mem self2 at_ _ laws (TcpEffect.flowOf_lt dp sp)
    | _ => exact ⟨_, rfl⟩

/-- Over lawful rows with a count, a predicted path answer other than `Row` files
nothing: `afterPredicted` gives the host back. -/
theorem afterPredicted_of_not_row {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {self1 : Tcp M Bf Rn Rw Ow} {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count self1.rows = ok count)
    {taken : Arrived} (notRow : ∀ i, taken ≠ .Row i)
    (self2 : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (at_ : Usize) :
    afterPredicted mem self1 net sp dp at_ taken self2 = ok self2 := by
  obtain ⟨o, filed⟩ := find_filed_ok laws counted net sp dp
  unfold afterPredicted
  rw [filed, bind_ok]
  cases o with
  | some _ => rfl
  | none =>
    cases taken with
    | Row i => exact absurd rfl (notRow i)
    | _ => rfl

end TcpLayerFlow
