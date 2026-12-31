import DnsEngine.Lemmas.Responder.Lookup.Chain.Next

/-! # The RCODE of the name that ends a lookup

A lookup ends with SERVFAIL only when it comes back to a name where it has been, and with REFUSED only when no zone has the name in the query. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupNegative

set_option autoImplicit false

namespace DnsResponderLookupChain

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR} {zones : List HeldZone}
  {q : Dns.Message} {qn : Dns.Question} {visited : List Dns.Name} {answer : List Dns.RR} {n : Dns.Name} {first : Bool}
  {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {at_ len : Usize}

/-- The reason for the RCODE that the name `n` leaves, when it is an error. -/
structure EndsWith (zones : List HeldZone) (qn : Dns.Question) (visited : List Dns.Name) (n : Dns.Name) (rcode : Nat) : Prop where
  failed : rcode = Dns.Rcode.servFail → ∃ v ∈ visited, Dns.Name.Equiv v n
  refused : rcode = Dns.Rcode.refused → ∀ z ∈ zones, z.2.1 = qn.qclass → ¬ Dns.Name.AtOrBelow qn.qname z.1.origin

theorem one_name_rcode (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn])
    (inv : WalkInv MI config held zones q qn visited answer n first s rp at_ len) {ask : responder.Ask}
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (.Ok .Done, s', rp')) :
    EndsWith zones qn visited n rp'.rcode.val := by
  have good := inv.ainv.good
  have answers (is : rp'.rcode = responder.write.NOERROR ∨ rp'.rcode = responder.write.NXDOMAIN ∨ rp'.rcode = responder.write.YXDOMAIN) :
      EndsWith zones qn visited n rp'.rcode.val := by
    have := is.imp (· ▸ noerror_val) (Or.imp (· ▸ nxdomain_val) (· ▸ yxdomain_val))
    constructor <;> intro error <;> simp only [Dns.Rcode.servFail, Dns.Rcode.refused] at error <;> omega
  have view {st : Slice U8} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) := drop_of_at (inv.named.2.2 st view)
  have lt {z : Usize} (inUse : z.val < (zoneRows MI s).length) : z.val < s.zones_len.val := zoneRows_length MI (good.toW MI none) ▸ inUse
  have node {z : Usize} (inUse : z.val < (zoneRows MI s).length)
      (run : responder.resolve.Server.node MI s { rp with aa := first || rp.aa } z at_ len = ok (.Ok .Done, s', rp')) :
      EndsWith zones qn visited n rp'.rcode.val := by
    obtain ⟨_, _, _, -, sel⟩ := ((node_ainv MI law (inv.head MI) z at_ len (lt inUse) n inv.named.1 inv.named.2.2 run).2 rfl).sel
    exact answers (.inl (sel.rcode.elim (·.trans inv.rcode) id))
  cases one_name_cases MI s rp at_ len first ask run .Done rfl with
  | loop _ followed =>
    obtain ⟨x, mem, type, owner⟩ := (followed_spec MI law inv.ainv at_ n inv.named.1 inv.named.2.2 followed).mp rfl
    obtain ⟨v, seen, same⟩ := inv.owners x mem type
    exact ⟨fun _ => ⟨v, seen, same.symm.trans owner⟩, fun is => absurd (servfail_val.symm.trans is) (by decide)⟩
  | outsideFirst isFirst isStage none_ outside =>
    obtain ⟨_, octets⟩ := view isStage
    have none_ := outside_none MI law good _ at_ rp.qclass n _ inv.named.1 octets none_
    obtain ⟨-, _, blocked, -, -, rfl⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ outside
    cases blocked with
    | false =>
      exact ⟨fun is => absurd (DnsEffect.Responder.Write.REFUSED_val.symm.trans is) (by decide), fun _ z isZone rclass above =>
        none_ z (inv.zones.symm ▸ isZone) (by rw [rclass, inv.qclass]) (below_congr (eqv_symm (inv.fst isFirst).2) (eqv_refl _) above)⟩
    | true => exact answers (.inr (.inl rfl))
  | outsideLater => exact answers (.inl inv.rcode)
  | referral _ isStage best zone cut atCut notDs ref =>
    exact answers (.inl (referral_rows MI law inv isStage best zone cut atCut notDs ref).2.1)
  | dsNode _ isStage best zone cut atCut isDs run =>
    obtain ⟨_, octets⟩ := view isStage
    exact node (dsnode_exempt MI law good q qn one isStage _ _ _ inv.qclass inv.qtype n _ inv.named.1 octets best zone cut atCut isDs).1 run
  | node _ isStage best zone cut _ run =>
    obtain ⟨_, octets⟩ := view isStage
    exact node (inzone MI law good isStage _ _ _ n _ inv.named.1 octets best zone cut).2.1 run
  | ent _ isStage best zone cut _ _ neg =>
    obtain ⟨_, octets⟩ := view isStage
    have inUse := (inzone MI law good isStage _ _ _ n _ inv.named.1 octets best zone cut).2.1
    exact answers (.inl ((negative_ainv MI law (inv.head MI) (by simp [rank]) _ (lt inUse) _ neg).2 rfl).2.1)
  | dname _ isStage _ _ _ _ _ above run =>
    obtain ⟨_, octets⟩ := view isStage
    obtain ⟨_, _, above⟩ := dname_above_some MI law good _ _ at_ n _ inv.named.1 octets _ above
    obtain ⟨_, _, _, made⟩ := dname_ainv MI law (inv.head MI) _ at_ len above.in_records (fun _ => above.kind_dname) n inv.named.1 inv.named.2.1
      inv.named.2.2 run
    obtain ⟨_, done⟩ := made.on_done rfl
    exact answers (done.out.elim (fun long => .inr (.inr long.rcode)) fun synth => .inl (synth.head.1.trans inv.rcode))
  | absent _ isStage best zone cut _ _ _ run =>
    obtain ⟨_, octets⟩ := view isStage
    have inUse := (inzone MI law good isStage _ _ _ n _ inv.named.1 octets best zone cut).2.1
    have wild {z : Usize} {source : Dns.Name} (out : DnsResponderLookupAbsent.WildC MI config held s z rp.qtype rp.any source n answer
      (first || rp.aa)
        (.Ok .Done) s' rp') : EndsWith zones qn visited n rp'.rcode.val := by
      obtain ⟨_, _, -, -, done, -⟩ := out
      obtain ⟨_, done⟩ := done rfl
      exact answers (.inl done.rcode)
    have missing (out : DnsResponderLookupAbsent.NxOut MI config held answer (first || rp.aa) (.Ok .Done) s' rp') :
        EndsWith zones qn visited n rp'.rcode.val := answers (.inr (.inl (out.1 rfl).2.1))
    rcases DnsResponderLookupAbsent.absent_spec MI law (inv.head MI) inv.rcode _ (lt inUse) at_ len n inv.named ask run with
      ⟨_, -, covered, uncovered⟩ | ⟨-, out⟩
    · exact (Classical.em _).elim (fun is => wild (covered is)) fun no => missing (uncovered no)
    · exact missing out

end DnsResponderLookupChain
