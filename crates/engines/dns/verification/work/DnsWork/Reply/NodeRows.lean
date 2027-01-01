import DnsWork.Reply.AddOnce
import DnsWork.Reply.Filling
import DnsWork.Reply.Negative
import DnsWork.Tables.Held
import FictionetEngineDnsCounted.responder_resolve_Server_node_rows_loop

/-! # The work of the records of one name

Each record of the store is looked at once. Those of the name go in the answer. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupExact (Cell StagedName)
open DnsResponderLookupFrame (Moves)
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Seats)
open Counted (Bounded uscalar_add_ok)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR} {kinds : Finset Nat}
  {earlier : List Dns.RR} {start s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- The answer began with aliases. -/
theorem Filling.aliases (hlaw : DnsResponderArena.MemoryLawful MI) (filling : Filling MI config held kinds earlier start s rp)
    (led : ∀ x ∈ earlier, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {n : Usize} {r : fictionet_proto_dns.dns_message.Record}
    (before : n.val < earlier.length) (read : responder.write.Server.row MI s n = ok r) : IsAlias r.kind := by
  obtain ⟨⟨answer, grown, inv, -⟩, -⟩ := filling
  obtain ⟨L, rows⟩ := inv.rows
  obtain rfl := rows.an
  obtain ⟨stage, view⟩ := ref_ok hlaw.stage s.arenas.stage
  have flat := row_flat rows.built (n := n) (by have := grown.length_le; rw [List.length_append]; omega) read view
  have isAlias := led _ (List.getElem_mem before)
  rw [(grown.trans (List.prefix_append L.an L.ns)).getElem before, flat.type_eq] at isAlias
  exact isAlias.imp (UScalar.eq_of_val_eq <| ·.trans CNAME_val.symm) (UScalar.eq_of_val_eq <| ·.trans DNAME_val.symm)

/-- `node` puts a row in the answer, or finds a copy of it there. -/
theorem Filling.put (hlaw : DnsResponderArena.MemoryLawful MI) (filling : Filling MI config held kinds earlier start s rp) {before z i : Usize}
    (few : before.val ≤ earlier.length) {n : Dns.Name} {wants : Nat → Prop} (hosts : HostKinds MI start z n wants kinds)
    {row : responder.RecordRow} {inRows : i.val < (recordRows MI s).length} {y : Dns.RR} (cell : Cell MI s z wants n i row true inRows y)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (run : responder.resolve.Server.add_once MI s rp before i = ok (.Ok (), s', rp')) :
    Filling MI config held kinds earlier start s' rp' ∧ Moves MI rp.staged.val s rp s' rp' := by
  obtain ⟨answer, grown, inv, types⟩ := filling.answer
  obtain ⟨-, moves, added⟩ := DnsResponderLookupExact.add_once_ainv MI hlaw inv (few.trans grown.length_le) i cell.lt run
  obtain ⟨inRows, y', isRow, added⟩ := added rfl
  obtain rfl := Option.some.inj (isRow.symm.trans (cell.is_row ▸ cell.row_ok.rr))
  refine ⟨?_, moves⟩
  rcases added with ⟨inv', -⟩ | inv'
  · exact ⟨⟨answer, grown, inv', types⟩, filling.keeps.trans (moves.keeps.mono (Nat.zero_le _))⟩
  · exact filling.grow grown types hosts cell rfl moves inv'

/-- Each row is looked at once, and those of the name are compared with the first `before` records of the answer and copied. -/
theorem node_rows_loop_work (hlaw : DnsResponderArena.MemoryLawful MI) (wanted : U16)
    (filling : Filling MI config held kinds earlier start s rp) {most : Nat} (seats : Seats MI start most)
    (led : ∀ x ∈ earlier, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {before : Usize} (few : before.val ≤ earlier.length) {z : Usize}
    (isZone : z.val < start.zones_len.val) {at_ : Usize} {n : Dns.Name} (valid : n.Valid) (staged : StagedName MI s rp at_ n)
    (hosts : HostKinds MI start z n (Dns.QuestionSelectsType wanted.val) kinds) (added : I32) (i : Usize) {each last : Nat}
    (rowSteps : 2610 * before.val + 67_200 ≤ each)
    (lastSteps : 1810 * (most + 1) + hostWork MI start most kinds.card + 910 ≤ last) :
    Bounded (Counted.responder.resolve.Server.node_rows_loop MI s rp z at_ wanted before added i)
      ((start.records_len.val - i.val) * each + last) := by
  refine Bounded.walk (n := start.records_len) (found := (s, rp, added))
    (turns := fun (now : responder.Server M Z R B O S X × responder.write.Reply × I32) =>
      Counted.responder.resolve.Server.node_rows_loop MI now.1 now.2.1 z at_ wanted before now.2.2)
    (fun now _ => Filling MI config held kinds earlier start now.1 now.2.1 ∧ StagedName MI now.1 now.2.1 at_ n)
    (fun _ i => (start.records_len.val - i.val) * each + last) (fun ⟨s, rp, added⟩ i ⟨filling, staged⟩ go => ?_) ⟨filling, staged⟩
  replace go lt s rp added next (step : i + 1#usize = ok next) := go lt (s, rp, added) next (uscalar_add_ok step)
  dsimp only at filling staged go ⊢
  have good := filling.good
  have tables := names_end hlaw good
  have rows := rows_copied hlaw good
  obtain ⟨-, -, rowsLen, zonesLen⟩ := DnsResponderLookupExact.keeps_rows MI filling.keeps
  rw [Counted.responder.resolve.Server.node_rows_loop.eq_def]
  by_cases lt : i < s.records_len
  · replace go := go (by scalar_tac)
    have short row c := rows.row i row c lt
    have aliases n r c (lt : n < before) (read : (Counted.responder.write.Server.row MI s n).run = ok (r, c)) : IsAlias r.kind :=
      filling.aliases hlaw led (by scalar_tac) ((Counted.responder.write.Server.row.erase ..).mpr ⟨_, read⟩)
    have named stage (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage) : Ends stage at_.val 255 :=
      (NameHere.staged valid (staged stage view)).ends
    have : each ≤ (start.records_len.val - i.val) * each := Nat.le_mul_of_pos_left _ (by scalar_tac)
    have left next (step : i + 1#usize = ok next) : (start.records_len.val - next.val) * each + each = (start.records_len.val - i.val) * each := by
      rw [← Nat.succ_mul, uscalar_add_ok step]
      congr 1
      scalar_tac
    have put {row b c₁ c₂ o c₃ stage same c₄ r s' rp' c₅ d} (read : (Counted.responder.store.Server.record MI s i).run = ok (row, c₁))
        (selects : (Counted.responder.resolve.selects wanted row.kind).run = ok (b, c₂)) (taken : (decide (row.zone = z) && b) = true)
        (octets : (Counted.responder.store.Server.octets MI s).run = ok (o, c₃))
        (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
        (owner : (Counted.zones.same_name o row.owner stage at_).run = ok (same, c₄)) (isSame : same = true)
        (run : (Counted.responder.resolve.Server.add_once MI s rp before i).run = ok ((r, s', rp'), c₅))
        (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d)) :
        Filling MI config held kinds earlier start s' rp' ∧ StagedName MI s' rp' at_ n :=
      have ⟨_, _, cell⟩ := DnsResponderLookupExact.node_cell MI hlaw good valid staged (.taken lt
        ((Counted.responder.store.Server.record.erase ..).mpr ⟨_, read⟩) ((Counted.responder.resolve.selects.erase ..).mpr ⟨_, selects⟩) taken
        ((Counted.responder.store.Server.octets.erase ..).mpr ⟨_, octets⟩) view
        (isSame ▸ (Counted.zones.same_name.erase ..).mpr ⟨_, owner⟩))
      have ⟨filling, moves⟩ := filling.put hlaw few hosts cell
        (goes_on more ▸ (Counted.responder.resolve.Server.add_once.erase ..).mpr ⟨_, run⟩)
      ⟨filling, staged.moves MI hlaw moves⟩
    rw [ite_eq_left lt]
    bound_done
  · have more := filling.additional_work hlaw seats
    have isZone : z < s.zones_len := by scalar_tac
    rw [ite_eq_right lt]
    bound_done

end DnsWork
