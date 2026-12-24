import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEgressFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapRowCheck
import StackProofs.Top.Glue.PollUdpColdWildcardManyPullQuietHeads
import UdpLayer.Top.UnsendableDropped

/-! # A first datagram that may not go -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsBc (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst
variable {mem : memory.Memory UM U P Rows Addr}

/-- A record's native entry is as long as its payload. -/
theorem BootstrapUdpEntry.length {q : Queue U P} {occ : BootstrapUdpOccurrence} {check : SourceCheck} {m : Meta}
    {es : List Meta} {met : Slice Meta} {pay : Slice U8} (entry : BootstrapUdpEntry occ check pay.val m)
    (view : UdpTxView mem q es met pay) (there : m ∈ es) : m.len.val = occ.payload.length := by
  have inside := UdpRing.layout_bounds view.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, there, rfl⟩)
  have octets := congrArg List.length entry.octetsEq
  rw [octetsOf, List.length_take, List.length_drop] at octets
  have whole : pay.val.length = pay.length := rfl
  simp only [UdpQueue.run] at inside
  omega

/-- What `unsendable` on row `i` did, whoever queued its first datagram: it stays, or it
left with its report. -/
theorem bootstrapUdp_unsendable (storage : UdpStorageLaws mem) {n i : Usize} {u u' : UdpState}
    {entries : List BootstrapUdpTracked} {now : U64} {p : layer.Pulled Ab}
    (table : BootstrapUdpTable mem n u entries) (plain : UdpTxPlain mem u) {a : AddressLists}
    (reads : ReadsAs mem.AddressListInst u.addresses a) (inside : i.val < n.val) {row : Socket U P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8} (read : (uRowsBc mem).row u.rows i = ok (some row))
    (view : UdpTxView mem row.tx (m :: rest) met pay) (run : Udp.unsendable mem u i now = ok (p, u')) :
    UdpPullFrame u u' ∧ UdpTxPlain mem u' ∧
      ((p = .Nothing ∧ BootstrapUdpTable mem n u' entries) ∨
        ∃ why, p = .Up (.Unsent i why m.remote) ∧ BootstrapUdpTable mem n u' (bootstrapUdpPopped i entries)) := by
  have laws := storage.rows
  have rowsOk := udpRowsOkOfLawful laws
  have first : Udp.first_copy mem u i = ok (some m) := (first_copy_ok mem _ _ _).mpr ((first_effect mem _ _ _).mpr
    (.socket read (front_view mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst view)))
  obtain ⟨rfl, _, _, _, put⟩ | ⟨held, notLocal, mid, rows, rfl, verdict, drop, recheck, rfl⟩ :=
    udp_unsendable_head first run
  · have chosen : udpDeferred mem { u with chosen := i } now = ok u' := put
    obtain ⟨frame, count, rows, _⟩ := udp_deferred_kept (s := { u with chosen := i }) rowsOk table.count inside read chosen
    have frame' : UdpPullFrame u u' := by unfold UdpPullFrame at frame ⊢; conv_lhs => rw [frame]
    obtain ⟨table', plain', _⟩ := bootstrapUdp_selected laws table plain frame' count rows
    exact ⟨frame', plain', .inl ⟨rfl, table'⟩⟩
  · cases drop with
    | kept =>
      obtain ⟨o, back, read', mutable⟩ := laws.1 u.rows i
      obtain rfl := Library.ok_inj (read.symm.trans read')
      cases recheck with
      | none absent => cases (Library.ok_pair_inj (mutable.symm.trans absent)).1
      | @some back' sk new there checked =>
        obtain ⟨same_, rfl⟩ := Library.ok_pair_inj (mutable.symm.trans there)
        obtain rfl := Option.some.inj same_
        obtain ⟨settled, wait, _⟩ := udpRowSettled_of_check storage reads (table.views i row read)
          (fun es met pay v => table.families i row es met pay read v) checked
        obtain ⟨count, each⟩ := laws.2.1 _ _ row back mutable new
        have kept : UdpRowsSettled mem u.rows (back (some new)) := by
          refine ⟨count, fun j h => ?_, fun j old h => ?_⟩
          · exact ((each j).trans (ite_eq_right fun e => by subst e; cases Library.ok_inj (h.symm.trans read))).trans h
          · by_cases here : j = i
            · subst here
              obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
              exact ⟨new, (each j).trans (ite_eq_left rfl), settled⟩
            · exact ⟨old, ((each j).trans (ite_eq_right here)).trans h, ⟨rfl, rfl, rfl, rfl⟩, id, fun es met pay v =>
                ⟨es, met, v, udpMetas_settled_refl es⟩⟩
        refine ⟨by unfold UdpPullFrame; rfl, plain.settled laws table.views kept rfl fun j old new' was now_ some_ => ?_,
          .inl ⟨rfl, table.settled laws kept rfl⟩⟩
        by_cases here : j = i
        · subst here
          obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans was))
          obtain rfl := Option.some.inj (Library.ok_inj (((each j).trans (ite_eq_left rfl)).symm.trans now_))
          exact .inl (by rw [← wait]; exact some_)
        · obtain rfl := Option.some.inj (Library.ok_inj ((((each j).trans (ite_eq_right here)).trans was).symm.trans now_))
          exact .inl some_
    | dropped refuse =>
      obtain ⟨tx', taken⟩ := refuse_takes_head rowsOk read view refuse
      have fields := taken.frame
      obtain ⟨o, back, read', mutable⟩ := laws.1 mid.rows i
      obtain rfl := Library.ok_inj (taken.rowAt.symm.trans read')
      cases recheck with
      | none absent => cases (Library.ok_pair_inj (mutable.symm.trans absent)).1
      | @some back' sk new there checked =>
        obtain ⟨same_, rfl⟩ := Library.ok_pair_inj (mutable.symm.trans there)
        obtain rfl := Option.some.inj same_
        have reads' : ReadsAs mem.AddressListInst mid.addresses a := by rw [fields]; exact reads
        have behind : ∀ es₁ met₁ pay₁, UdpTxView mem tx' es₁ met₁ pay₁ → ∀ x ∈ es₁,
            same_family x.local x.remote = ok true := by
          intro es₁ met₁ pay₁ v x there_
          obtain ⟨rfl, rfl⟩ := udpTxView_unique taken.view v
          exact table.families i row _ met _ read view x (List.mem_cons_of_mem _ there_)
        obtain ⟨settled, wait, checks⟩ := udpRowSettled_of_check storage reads' ⟨_, _, _, taken.view⟩ behind checked
        obtain ⟨es', met', view', pairs⟩ := settled.views _ _ _ taken.view
        obtain ⟨count, each⟩ := laws.2.1 _ _ _ back mutable new
        obtain ⟨table', plain'⟩ := bootstrapUdp_left (u' := { mid with rows := back (some new) }) (slot := i) table plain
          (new := new) (count.trans taken.count) read ((each i).trans (ite_eq_left rfl))
          (fun j h => ((each j).trans (ite_eq_right h)).trans (taken.rowOther j h)) (by rw [fields])
          settled.settings checks wait view view' pairs
        refine ⟨by unfold UdpPullFrame; rw [fields], plain', .inr ?_⟩
        cases notLocal
        · exact ⟨.DoesNotFit, rfl, table'⟩
        · exact ⟨.SourceNotLocal, rfl, table'⟩

end StackGlue.Poll
