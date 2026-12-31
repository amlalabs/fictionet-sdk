import DnsEngine.Lemmas.Responder.Lookup.Full.NameOwed

/-! # `node` fails only when too many records are demanded

`node` answers for a name that has records: with its CNAME, which leads to another name, or with the RRs that the query asks for. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupNegative
  DnsResponderLookupSets
open DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {demand : Demand}
  {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}

theorem node_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp 0) {z at_ len : Usize}
    {m : Dns.Name} (valid : m.Valid) (staged : StagedName MI s rp at_ m) (isZone : z.val < s.zones_len.val)
    (unled : ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m) (owed : NameOwed MI demand s rp.qtype rp.any z m id)
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) : Comes most demand (After MI config most demand s' rp') r := by
  have good := saying.good
  obtain ⟨_, besideRun, besideAt⟩ := beside_answers_spec MI law good z at_ rp.qtype m valid staged
  -- the CNAME goes in the answer
  have led {b : Bool} {st : Slice U8} {c : Usize} {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply}
      {r : core.result.Result Usize responder.resolve.Full} (beside : responder.resolve.Server.beside_answers MI s z at_ rp.qtype = ok b)
      (wanted : cnameWanted rp.qtype b = true) (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (first : responder.store.Server.first_at MI s z st at_ (some responder.store.CNAME) = ok (some c))
      (add : responder.resolve.Server.add MI s rp .Answer c .Own = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ L, Saying MI config most demand .Answer L s1 rp1 0) r := by
    obtain rfl := DnsEffect.Lib.ok_inj (besideRun.symm.trans beside)
    simp only [cnameWanted, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at wanted
    obtain ⟨_, there⟩ := drop_of_at (staged st view)
    obtain ⟨inUse, y, found⟩ := first_at_some MI law good z st at_ _ m _ valid there c first
    obtain ⟨_, _, read, rowOk⟩ := row_view MI law (good.toW MI none) c found.in_records
    obtain rfl := Option.some.inj (found.rr_eq.symm.trans rowOk.rr)
    have kind := found.kind_eq _ rfl
    have isCname : y.type.val = Dns.RRType.cname := by rw [(rrOf_fields rowOk.rr).1, fin16_val, kind, CNAME_val]; rfl
    have asked := owed.alias y ⟨wanted.1.1, wanted.1.2, fun is => wanted.2 (besideAt.mpr is), ZoneRow.held ⟨inUse, found.zone_eq, rowOk.rr⟩,
      found.name_equiv, isCname⟩
    have new : ∀ x ∈ L.an, ¬ Dns.SameRR x y := fun x mem same =>
      unled x mem ((congrArg Fin.val same.1.2.2.1).trans isCname) (eqv_trans same.1.1 found.name_equiv)
    have := owner_short rowOk
    have := cname_short rowOk good.sizes.octets kind
    rcases saying.add law le_rfl (owner := .Own) (m := y.name) (extra' := 0) read rowOk found.in_records (fun _ _ is => nomatch is)
      (.answer asked new)
      (by simp only [ownerLen]; omega) (Nat.zero_le _) add with ⟨-, saying⟩ | ⟨due, many⟩
    · exact .on ⟨_, saying⟩
    · exact .full due many
  -- the RRs that the query asks for go in the answer
  have walk {w : U16} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
      (notLed : ∀ y, ¬ Leads MI s rp.qtype z m y)
      (answered : responder.resolve.Server.answered_type MI s rp z at_ = ok (.Ok w))
      (walk : Node.Walk MI z at_ w (rp.answers = 0#usize) s rp 0#i32 0#usize r s' rp') :
      Comes most demand (After MI config most demand s' rp') r := by
    refine node_walk_full law valid walk (saying.mono (Nat.zero_le _)) staged isZone (.start fun x mem => ?_)
      (owed.data notLed (answered_type_spec MI law good z at_ m valid staged answered))
    obtain ⟨_, _, built⟩ := saying.built
    have := List.length_pos_of_mem mem
    have := built.answers_len
    exact decide_eq_false fun none_ => by have : rp.answers.val = 0 := by simp [none_]
                                          omega
  cases (node_effect ..).mp run with
  | cname beside wanted view first add =>
    cases led beside wanted view first add with
    | on next => exact .on next
  | cnameFull beside wanted view first add =>
    cases led beside wanted view first add with
    | full due many => exact .full due many
  | noCname beside wanted view first answered rows =>
    refine walk (fun y ⟨_, _, _, held, owner, isCname⟩ => ?_) answered rows
    obtain ⟨_, there⟩ := drop_of_at (staged _ view)
    obtain ⟨_, first', none_⟩ := first_at_spec MI law (good.toW MI none) z _ at_ (some responder.store.CNAME) m _ valid there
    obtain rfl := DnsEffect.Lib.ok_inj (first.symm.trans first')
    obtain ⟨j, inUse, zone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ y).mp held
    refine none_.mp rfl j inUse y rr (UScalar.eq_of_val_eq zone) (fun _ is => ?_) owner
    obtain rfl := Option.some.inj is
    exact UScalar.eq_of_val_eq (by rw [CNAME_val, ← fin16_val, ← (rrOf_fields rr).1, isCname]; rfl)
  | unheld _ _ answered =>
    obtain ⟨isAny, none_⟩ := answered_type_none MI law good z at_ m valid staged answered
    exact .full saying.due (absurd · (owed.untried isAny none_))
  | data beside notWanted answered rows =>
    obtain rfl := DnsEffect.Lib.ok_inj (besideRun.symm.trans beside)
    refine walk (fun y led => ?_) answered rows
    simp [cnameWanted, led.notCname, led.notAny, mt besideAt.mp led.alone] at notWanted

end DnsResponderFull
