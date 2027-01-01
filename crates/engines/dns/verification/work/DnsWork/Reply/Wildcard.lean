import DnsWork.Reply.Node
import FictionetEngineDnsCounted.responder_resolve_Server_wildcard

/-! # The work of a wildcard

Each record of the store is looked at once. Those of the wildcard go in the answer, with the name of the query. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupExact (Cell StagedName StarWants)
open DnsResponderLookupFrame (Moves)
open DnsResponderLookupNegative (AInv NameIs)
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Seats)
open DnsEffect.Responder.Resolve (Wildcard.Walk)
open Counted (Bounded Goes uscalar_add_ok)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR} {kinds : Finset Nat}
  {earlier answer : List Dns.RR} {start s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- `wildcard` puts a row in the answer, with the name `n` of the query. -/
theorem Filling.star (hlaw : DnsResponderArena.MemoryLawful MI) (filling : Filling MI config held kinds earlier start s rp) {z i at_ len : Usize}
    {n source : Dns.Name} (named : NameIs MI s rp at_ len n) {wants : Nat → Prop} (hosts : HostKinds MI start z source wants kinds)
    {row : responder.RecordRow} {inRows : i.val < (recordRows MI s).length} {y : Dns.RR} (cell : Cell MI s z wants source i row true inRows y)
    {d : Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (run : responder.resolve.Server.add MI s rp .Answer i (.Staged at_ len) = ok (.Ok d, s', rp')) :
    Filling MI config held kinds earlier start s' rp' ∧ Moves MI rp.staged.val s rp s' rp' := by
  obtain ⟨answer, grown, inv, types⟩ := filling.answer
  obtain ⟨L, rows⟩ := inv.rows
  obtain rfl := rows.an
  have owner a l (same : responder.resolve.Owner.Staged at_ len = .Staged a l) : NameIs MI s rp a l n := by cases same; exact named
  have kept := add_inv MI hlaw inv.toInv .Answer le_rfl i _ n cell.lt owner (addrRow_low _ (by simp [rank])) run
  obtain ⟨inRows, y', added⟩ := (add_built MI hlaw inv.good rp L .Answer i _ n cell.lt rows.built rows.isOpen owner run).on_ok d rfl
  obtain rfl := Option.some.inj (added.rr.symm.trans (cell.is_row ▸ cell.row_ok.rr))
  have inv' := (kept.on_ok d rfl).1
  obtain ⟨L', rows'⟩ := inv'.rows
  obtain rfl := DnsResponderLookupNegative.built_unique rows'.built added.built
  exact ⟨filling.grow (x := { y' with «name» := n }) grown types hosts cell rfl kept.moves
    (.ofRows inv'.good inv'.data ⟨rows'.built, rows'.allFrom, rows'.isOpen, rfl⟩), kept.moves⟩

theorem wildcard_rows_loop_work (hlaw : DnsResponderArena.MemoryLawful MI) (wanted qtype : U16) (cname : Bool)
    (filling : Filling MI config held kinds earlier start s rp) {most : Nat} (seats : Seats MI start most) {z : Usize}
    (isZone : z.val < start.zones_len.val) {at_ len star : Usize} {n source : Dns.Name} (named : NameIs MI s rp at_ len n) (valid : source.Valid)
    (staged : StagedName MI s rp star source) (hosts : HostKinds MI start z source (StarWants wanted cname) kinds) (all : Bool)
    (next : Option (Usize × Usize)) (added : I32) (i : Usize) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.wildcard_rows_loop MI s rp z star wanted at_ len qtype cname next added i))
      ((start.records_len.val - i.val) * 67_200 + if all then 1810 * (most + 1) + hostWork MI start most kinds.card + 910 else 0) := by
  refine Bounded.walk (n := start.records_len) (found := (s, rp, next, added))
    (turns := fun (now : responder.Server M Z R B O S X × responder.write.Reply × Option (Usize × Usize) × I32) i => Counted.ending (Goes all)
      (Counted.responder.resolve.Server.wildcard_rows_loop MI now.1 now.2.1 z star wanted at_ len qtype cname now.2.2.1 now.2.2.2 i))
    (fun now _ => Filling MI config held kinds earlier start now.1 now.2.1 ∧ NameIs MI now.1 now.2.1 at_ len n ∧
      StagedName MI now.1 now.2.1 star source)
    (fun _ i => (start.records_len.val - i.val) * 67_200 + if all then 1810 * (most + 1) + hostWork MI start most kinds.card + 910 else 0)
    (fun ⟨s, rp, next, added⟩ i ⟨filling, named, staged⟩ go => ?_) ⟨filling, named, staged⟩
  replace go lt s rp found added next (step : i + 1#usize = ok next) := go lt (s, rp, found, added) next (uscalar_add_ok step)
  dsimp only at filling named staged go ⊢
  have good := filling.good
  obtain ⟨-, -, rowsLen, zonesLen⟩ := DnsResponderLookupExact.keeps_rows MI filling.keeps
  by_cases lt : i < s.records_len
  · replace go := go (by scalar_tac)
    have short row c := (rows_copied hlaw good).row i row c lt
    have here stage (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage) : Ends stage star.val 255 :=
      (NameHere.staged valid (staged stage view)).ends
    have put {row b c₁ c₂ o c₃ stage same c₄ r s' rp' c₅ d} (read : (Counted.responder.store.Server.record MI s i).run = ok (row, c₁))
        (selects : (Counted.responder.resolve.selects wanted row.kind).run = ok (b, c₂))
        (taken : (decide (row.zone = z) && (b || (decide (row.kind = responder.store.CNAME) && cname))) = true)
        (octets : (Counted.responder.store.Server.octets MI s).run = ok (o, c₃))
        (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
        (owner : (Counted.zones.same_name o row.owner stage star).run = ok (same, c₄)) (isSame : same = true)
        (run : (Counted.responder.resolve.Server.add MI s rp .Answer i (.Staged at_ len)).run = ok ((r, s', rp'), c₅))
        (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d)) :
        Filling MI config held kinds earlier start s' rp' ∧ NameIs MI s' rp' at_ len n ∧ StagedName MI s' rp' star source :=
      have ⟨_, _, cell⟩ := DnsResponderLookupExact.star_cell MI hlaw good valid staged (.taken lt
        ((Counted.responder.store.Server.record.erase ..).mpr ⟨_, read⟩) ((Counted.responder.resolve.selects.erase ..).mpr ⟨_, selects⟩) taken
        ((Counted.responder.store.Server.octets.erase ..).mpr ⟨_, octets⟩) view
        (isSame ▸ (Counted.zones.same_name.erase ..).mpr ⟨_, owner⟩))
      have ⟨filling, moves⟩ := filling.star hlaw named hosts cell (goes_on more ▸ (Counted.responder.resolve.Server.add.erase ..).mpr ⟨_, run⟩)
      ⟨filling, named.moves moves hlaw, staged.moves MI hlaw moves⟩
    have : start.records_len.val - i.val ≠ 0 := by scalar_tac
    generalize (if all then 1810 * (most + 1) + hostWork MI start most kinds.card + 910 else 0) = last at go ⊢
    rw [Counted.responder.resolve.Server.wildcard_rows_loop.eq_def, ite_eq_left lt]
    ending_done
  · cases next with
    | some =>
      rw [Counted.responder.resolve.Server.wildcard_rows_loop.eq_def, ite_eq_right lt]
      exact Bounded.ending_pure _ _
    | none =>
      have rows := rows_copied hlaw good
      have more := filling.additional_work hlaw seats
      have isZone : z < s.zones_len := by scalar_tac
      refine (Bounded.stops all (K := 1810 * (most + 1) + hostWork MI start most kinds.card + 910) ?_ fun ⟨_, _, _⟩ c run => ?_).mono
          (Nat.le_add_left ..)
      · rw [Counted.responder.resolve.Server.wildcard_rows_loop.eq_def, ite_eq_right lt]
        bound_done
      · have past : ¬ i.val < s.records_len.val := lt
        cases DnsEffect.Responder.Resolve.Wildcard.to_walk ((Counted.responder.resolve.Server.wildcard_rows_loop.erase ..).mpr ⟨_, run⟩) with
        | pass cell | added cell | full cell => cases cell <;> contradiction
        | nodata | answered => cases ‹core.result.Result Unit responder.resolve.Full› <;> simp [DnsEffect.Responder.Resolve.doneOr]

theorem wildcard_work (hlaw : DnsResponderArena.MemoryLawful MI) (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {most : Nat} (seats : Seats MI s most) {z : Usize}
    (isZone : z.val < s.zones_len.val) {at_ len star : Usize} {n source : Dns.Name} (named : NameIs MI s rp at_ len n) (valid : source.Valid)
    (staged : StagedName MI s rp star source) (all : Bool) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.wildcard MI s rp z at_ len star))
      (69_800 * s.records_len.val + 50 + if all then 1810 * most + 2720 + hostWork MI s most (mostKinds rp.qtype rp.any) else 0) := by
  have good := inv.good
  have here stage view := (NameHere.staged valid (staged stage view)).ends
  have chosen {r c wanted} (answered : (Counted.responder.resolve.Server.answered_type MI s rp z star).run = ok (r, c))
      (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue wanted)) (cname : Bool) :
      Bounded (Counted.ending (Goes all)
        (Counted.responder.resolve.Server.wildcard_rows_loop MI s rp z star wanted at_ len rp.qtype cname none 0#i32 0#usize))
        (67_200 * s.records_len.val + if all then 1810 * most + 2720 + hostWork MI s most (mostKinds rp.qtype rp.any) else 0) := by
    obtain ⟨kinds, few, hosts⟩ := answered_kinds good (DnsResponderLookupExact.answered_type_spec MI hlaw good z star source valid staged
      (goes_on more ▸ (Counted.responder.resolve.Server.answered_type.erase ..).mpr ⟨_, answered⟩))
    refine (wildcard_rows_loop_work hlaw wanted rp.qtype cname (.start inv led kinds) seats isZone named valid staged (fun y mem taken host => ?_) all
      none 0#i32 0#usize).mono ?_
    · refine hosts y mem ⟨taken.1, taken.2.resolve_right fun ⟨isCname, _⟩ => ?_⟩ host
      simp [isCname, hostTypes, Dns.RRType.cname] at host
    · have := hostWork_mono (MI := MI) (s := s) most few
      rw [show (0#usize).val = 0 from rfl, Nat.sub_zero]
      split <;> omega
  unfold Counted.responder.resolve.Server.wildcard Counted.responder.resolve.Server.wildcard_rows
  generalize (if all then 1810 * most + 2720 + hostWork MI s most (mostKinds rp.qtype rp.any) else 0) = last at chosen ⊢
  ending_done

end DnsWork
