import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenance

/-! # The native UDP calls of an ingress, in order, and what they queued

A received frame reaches UDP through three native calls only: an arrival, the
path lesson taken back, and `unblocked`. `UdpRxTrace` lists them from one native
UDP state to the next. `UdpRxGained` is what they did to the rows: each receive
queue grew at its end by the datagrams the trace accepted for it, and nothing
else of a row changed but its deferral mark. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev rowsTr (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

inductive UdpRxTrace (mem : memory.Memory UM U P Rows Addr) :
    UdpState → List UdpPullHistoryItem → List UdpRxGain → UdpState → Prop
  | stop (s : UdpState) : UdpRxTrace mem s [] [] s
  | unblocked {s mid next : UdpState} {pulls : List UdpPullHistoryItem} {gained : List UdpRxGain}
      (run : Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked mem s = ok mid)
      (rest : UdpRxTrace mem mid pulls gained next) : UdpRxTrace mem s pulls gained next
  | learned {s next : UdpState} {pulls : List UdpPullHistoryItem} {gained : List UdpRxGain}
      (rest : UdpRxTrace mem { s with too_big := none } pulls gained next) : UdpRxTrace mem s pulls gained next
  | arrive {s mid next : UdpState} {pulls : List UdpPullHistoryItem} {gained : List UdpRxGain} {now : U64}
      {record : Bl} {result : UdpEffect.TakeArrival} {gain : Option UdpRxGain}
      (run : (UdpTakes mem).arrive s now record = ok (result, mid))
      (fate : UdpArrivalFate mem s record result mid gain)
      (rest : UdpRxTrace mem mid pulls gained next) :
      UdpRxTrace mem s (.below record :: answer result ++ pulls) (gain.toList ++ gained) next

/-- The datagrams of `gained` on row `i`, oldest first. -/
def udpGainedOn (gained : List UdpRxGain) (i : Usize) : List UdpRxGain := gained.filter fun g => decide (g.slot = i)

/-- Row `i` before and after. -/
inductive UdpRowGained (mem : memory.Memory UM U P Rows Addr) (before after : Rows) (gained : List UdpRxGain)
    (i : Usize) : Prop where
  | none (old : (rowsTr mem).row before i = ok none) (new : (rowsTr mem).row after i = ok none)
      (nothing : udpGainedOn gained i = []) : UdpRowGained mem before after gained i
  | some {old new : Socket U P} (read : (rowsTr mem).row before i = ok (some old))
      (read' : (rowsTr mem).row after i = ok (some new))
      (fields : new = { old with rx := new.rx, deferred := new.deferred })
      (quiet : udpGainedOn gained i = [] → new.rx = old.rx)
      (grew : ∀ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst old.rx es met pay →
        ∃ kept ms met', ∃ pay' : Slice U8, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
            mem.coreconvertAsRefSelf_PayloadSliceU8Inst new.rx (kept ++ ms) met' pay' ∧
          kept.map (waitingOf pay'.val) = es.map (waitingOf pay.val) ∧
          ms.map (.of i pay'.val) = udpGainedOn gained i) : UdpRowGained mem before after gained i

structure UdpRxGained (mem : memory.Memory UM U P Rows Addr) (before after : Rows) (gained : List UdpRxGain) :
    Prop where
  count : (rowsTr mem).count after = (rowsTr mem).count before
  row : ∀ i, UdpRowGained mem before after gained i

theorem UdpRxTrace.append {mem : memory.Memory UM U P Rows Addr} {a b c : UdpState}
    {pulls later : List UdpPullHistoryItem} {gained more : List UdpRxGain}
    (first : UdpRxTrace mem a pulls gained b) (second : UdpRxTrace mem b later more c) :
    UdpRxTrace mem a (pulls ++ later) (gained ++ more) c := by
  induction first with
  | stop => exact second
  | unblocked run _ next => exact .unblocked run (next second)
  | learned _ next => exact .learned (next second)
  | arrive run fate _ next => rw [List.append_assoc, List.append_assoc]; exact .arrive run fate (next second)

theorem udpGainedOn_append (a b : List UdpRxGain) (i : Usize) :
    udpGainedOn (a ++ b) i = udpGainedOn a i ++ udpGainedOn b i := List.filter_append ..

theorem UdpRxGained.refl {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTr mem)) (r : Rows) :
    UdpRxGained mem r r [] := by
  refine ⟨rfl, fun i => ?_⟩
  obtain ⟨o, _, access⟩ := rows.law.agree r i
  cases o with
  | none => exact .none access.row access.row rfl
  | some sock => exact .some access.row access.row rfl (fun _ => rfl) fun es met pay view =>
      ⟨es, [], met, pay, by rwa [List.append_nil], rfl, rfl⟩

theorem UdpRxGained.trans {mem : memory.Memory UM U P Rows Addr} {a b c : Rows} {gained more : List UdpRxGain}
    (left : UdpRxGained mem a b gained) (right : UdpRxGained mem b c more) :
    UdpRxGained mem a c (gained ++ more) := by
  refine ⟨right.count.trans left.count, fun i => ?_⟩
  cases left.row i with
  | none old mid none₁ =>
    cases right.row i with
    | none _ new none₂ => exact .none old new (by rw [udpGainedOn_append, none₁, none₂]; rfl)
    | some mid' => cases Library.ok_inj (mid.symm.trans mid')
  | some old mid fields quiet grew =>
    cases right.row i with
    | none mid' => cases Library.ok_inj (mid.symm.trans mid')
    | some mid' new fields' quiet' grew' =>
      obtain rfl := Option.some.inj (Library.ok_inj (mid.symm.trans mid'))
      refine .some old new (by rw [fields', fields]) (fun none_ => ?_) fun es met pay view => ?_
      · rw [udpGainedOn_append, List.append_eq_nil_iff] at none_
        exact (quiet' none_.2).trans (quiet none_.1)
      · obtain ⟨kept₁, ms, _, pay₁, view₁, older₁, gains₁⟩ := grew es met pay view
        obtain ⟨kept₂, ms', met₂, pay₂, view₂, older₂, gains₂⟩ := grew' _ _ _ view₁
        refine ⟨kept₂.take kept₁.length, kept₂.drop kept₁.length ++ ms', met₂, pay₂, ?_, ?_, ?_⟩
        · rwa [← List.append_assoc, List.take_append_drop]
        · rw [List.map_take, older₂, List.map_append, List.take_left' (by simp)]
          exact older₁
        · have hdrop : (kept₂.drop kept₁.length).map (UdpRxGain.of i pay₂.val) = ms.map (UdpRxGain.of i pay₁.val) := by
            have hw : (kept₂.drop kept₁.length).map (waitingOf pay₂.val) = ms.map (waitingOf pay₁.val) := by
              rw [List.map_drop, older₂, List.map_append, List.drop_left' (by simp)]
            have hm := congrArg (List.map fun w : Waiting => UdpRxGain.mk i w.remote w.local w.port w.entry w.data) hw
            rw [List.map_map, List.map_map] at hm
            exact hm
          rw [udpGainedOn_append, ← gains₁, ← gains₂, List.map_append, hdrop]

/-- A write of one row's receive queue that added `gained`. -/
private theorem UdpRxGained.of_write {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTr mem))
    {r : Rows} {slot : Usize} {sock : Socket U P} {back : Option (Socket U P) → Rows} {rx' : Queue U P}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} {gained : List UdpRxGain}
    (access : (rowsTr mem).row_mut r slot = ok (some sock, back))
    (view : View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      sock.rx es met pay) (quiet : gained = [] → rx' = sock.rx) (one : ∀ g ∈ gained, g.slot = slot)
    (grew : ∃ kept ms met', ∃ pay' : Slice U8, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst rx' (kept ++ ms) met' pay' ∧
      kept.map (waitingOf pay'.val) = es.map (waitingOf pay.val) ∧ ms.map (.of slot pay'.val) = gained) :
    UdpRxGained mem r (back (some { sock with rx := rx' })) gained := by
  have write := rows.law.write r slot sock back access { sock with rx := rx' }
  obtain ⟨_, _, old⟩ := rows.law.agree r slot
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (old.row_mut.symm.trans access)
  refine ⟨write.count, fun i => ?_⟩
  by_cases here : i = slot
  · subst here
    have all : udpGainedOn gained i = gained := List.filter_eq_self.mpr fun g hg => decide_eq_true (one g hg)
    refine .some old.row (by rw [write.rows, ite_eq_left rfl]) rfl (fun none_ => quiet (all.symm.trans none_))
      fun es' met' pay' view' => ?_
    obtain ⟨rfl, rfl, rfl⟩ := view_det view view'
    rwa [all]
  · have none_ : udpGainedOn gained i = [] := List.filter_eq_nil_iff.mpr fun g hg at_ =>
      here ((of_decide_eq_true at_).symm.trans (one g hg))
    have same_ := write.rows i
    rw [ite_eq_right here] at same_
    obtain ⟨o, _, other⟩ := rows.law.agree r i
    cases o with
    | none => exact .none other.row (same_.trans other.row) none_
    | some sk => exact .some other.row (same_.trans other.row) rfl (fun _ => rfl) fun es met pay view =>
        ⟨es, [], met, pay, by rwa [List.append_nil], rfl, none_.symm⟩

/-- One native arrival. -/
theorem UdpArrivalFate.gained {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTr mem))
    {s next : UdpState} {record : Bl} {result : UdpEffect.TakeArrival} {gain : Option UdpRxGain}
    (fate : UdpArrivalFate mem s record result next gain) :
    UdpRxGained mem s.rows next.rows gain.toList := by
  have stay : ∀ {q : Queue U P} {es : List Meta} {met : Slice Meta} {pay : Slice U8} {slot : Usize},
      View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        q es met pay →
      ∃ kept ms met', ∃ pay' : Slice U8, View mem.coreconvertAsRefSelf_MetaSliceMetaInst
          mem.coreconvertAsRefSelf_PayloadSliceU8Inst q (kept ++ ms) met' pay' ∧
        kept.map (waitingOf pay'.val) = es.map (waitingOf pay.val) ∧
        ms.map (UdpRxGain.of slot pay'.val) = [] :=
    fun {_ es met pay _} v => ⟨es, [], met, pay, by rwa [List.append_nil], rfl, rfl⟩
  cases fate with
  | bad | noRow | control => exact .refl rows _
  | full _ _ access view =>
    exact .of_write rows access view (fun _ => rfl) (by simp) (stay view)
  | queued _ _ access view after older =>
    exact .of_write rows access view (by simp) (by simp [UdpRxGain.of]) ⟨_, _, _, _, after, older, rfl⟩

private theorem UdpUnblocked.gained {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTr mem))
    {s next : UdpState} (read : UdpUnblocked mem s next) : UdpRxGained mem s.rows next.rows [] := by
  refine ⟨read.count, fun i => ?_⟩
  obtain ⟨o, _, access⟩ := rows.law.agree s.rows i
  have now := read.row i
  rw [access.row, Std.bind_ok] at now
  cases o with
  | none => exact .none access.row now rfl
  | some sock => exact .some access.row now rfl (fun _ => rfl) fun es met pay view =>
      ⟨es, [], met, pay, by rwa [List.append_nil], rfl, rfl⟩

theorem UdpRxTrace.gained {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTr mem)) {n : Usize}
    {s next : UdpState} {pulls : List UdpPullHistoryItem} {gained : List UdpRxGain}
    (count : (rowsTr mem).count s.rows = ok n) (trace : UdpRxTrace mem s pulls gained next) :
    UdpRxGained mem s.rows next.rows gained := by
  induction trace with
  | stop => exact .refl rows _
  | unblocked run _ next =>
    have read := (udp_unblocked_of_run rows count run).1
    exact (read.gained rows).trans (next (read.count.trans count))
  | learned _ next => exact next count
  | arrive _ fate _ next =>
    have one := fate.gained rows
    exact one.trans (next (one.count.trans count))

/-- Every other field of the UDP state, but the stored path report and the time of
the last deferral. -/
theorem UdpRxTrace.fields {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (rowsTr mem)) {n : Usize}
    {s next : UdpState} {pulls : List UdpPullHistoryItem} {gained : List UdpRxGain}
    (count : (rowsTr mem).count s.rows = ok n) (trace : UdpRxTrace mem s pulls gained next) :
    next = { s with rows := next.rows, too_big := next.too_big, deferred_at := next.deferred_at } := by
  induction trace with
  | stop => rfl
  | unblocked run _ next =>
    have read := (udp_unblocked_of_run rows count run).1
    rw [next (read.count.trans count), read.fields]
  | learned _ next => rw [next count]
  | arrive _ fate _ next =>
    rw [next ((fate.gained rows).count.trans count)]
    cases fate <;> rfl

#print axioms UdpRxTrace.gained
#print axioms UdpRxTrace.fields

end StackGlue.Poll
