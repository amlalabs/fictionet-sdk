import DnsEngine.Lemmas.Names.Wire
import DnsEngine.Lemmas.Responder.Lookup.Full.StarOwed

/-! # `absent` fails only when too many records are demanded

A name that the zone does not have gets the records of a wildcard, or the SOA. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupNegative DnsResponderLookupAbsent
open DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {demand : Demand}
  {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {z : Usize}

/-- A name is no longer than one below it. -/
theorem below_long {n above : Dns.Name} (below : Dns.Name.AtOrBelow n above) : above.flat.length ≤ n.flat.length := by
  obtain ⟨labels, is⟩ := below
  rw [flat_length, flat_length, ← DnsNameWire.wireLength_canon above, ← DnsNameWire.wireLength_canon n, ← is]
  clear is
  induction labels with
  | nil => exact le_rfl
  | cons l rest ih => exact ih.trans (by simp only [Dns.Name.wireLength, List.cons_append, List.foldr_cons]; omega)

/-- A name that the zone has is no longer than the store. -/
theorem occupied_long (good : StoreGood MI config s) {n : Dns.Name} (held : Occupied MI s z n) : n.flat.length ≤ (octetsOf MI s).length := by
  obtain ⟨j, inUse, y, rr, -, below⟩ := held
  obtain ⟨_, ok_⟩ := good.rows _ (List.getElem_mem inUse)
  obtain rfl := Option.some.inj (rr.symm.trans ok_.rr)
  obtain ⟨-, len, inside, -⟩ := ok_.owner
  have := below_long below
  have := good.sizes.octets
  omega

/-- The SOA goes in the reply, unless `absent` leaves the name to the caller. -/
theorem nxdomain_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp 0)
    (isZone : z.val < s.zones_len.val)
    (owed : SoaOwed MI demand s z.val) {at_ len : Usize} {ask : responder.Ask}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.nxdomain MI s rp z at_ len ask = ok (r, s', rp')) : Comes most demand (After MI config most demand s' rp') r := by
  have blocked : Saying MI config most demand .Answer L s { rp with blocked := true } 0 :=
    { saying with built := saying.built.withHead rfl rfl rfl rfl rfl rfl, staged := saying.staged }
  cases (nxdomain_effect ..).mp run with
  | blocked _ _ run => exact (negative_full law blocked (Nat.zero_le _) isZone owed run).done
  | missing => exact .on (saying.ends (Nat.zero_le _))
  | negative _ _ _ run => exact (negative_full law saying (Nat.zero_le _) isZone owed run).done

theorem absent_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp 0) {held : List Dns.RR}
    (inv : AInv MI config held .Answer L.an s rp) {at_ len : Usize} {m : Dns.Name} (named : NameIs MI s rp at_ len m)
    (isZone : z.val < s.zones_len.val)
    (olds : ∀ x ∈ L.an, ∀ y ∈ zoneRRs MI s z.val, ¬ Dns.SameRR x { y with «name» := m })
    (star : ∀ k, Encloser MI s z m k → Occupied MI s z (Dns.wildcardLabel :: m.drop k) →
      NameOwed MI demand s rp.qtype rp.any z (Dns.wildcardLabel :: m.drop k) fun y => { y with «name» := m })
    (noStar : ((∀ k, 0 < k → k ≤ m.length → ¬ Occupied MI s z (m.drop k)) ∨
        ∃ k, Encloser MI s z m k ∧ ¬ Occupied MI s z (Dns.wildcardLabel :: m.drop k)) →
      SoaOwed MI demand s z.val)
    {ask : responder.Ask} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.absent MI s rp z at_ len ask = ok (r, s', rp')) : Comes most demand (After MI config most demand s' rp') r := by
  -- the stage is written, and the reply has the same records
  have onStage {s2 : responder.Server M Z R B O S X} {rp2 : responder.write.Reply} {k extra : Nat} (keeps : Keeps MI k s s2)
      (inv : AInv MI config held .Answer L.an s2 rp2) (staged : rp2.staged.val ≤ rp.staged.val + extra) :
      Saying MI config most demand .Answer L s2 rp2 extra := by
    obtain ⟨L', built, -, isOpen, an⟩ := inv.rows
    obtain rfl := open_unique saying.isOpen isOpen an
    exact { saying with good := inv.good, room := saying.room.keeps law keeps, built, staged := by have := saying.staged; omega }
  cases absent_finds MI law inv z at_ len m named ask run with
  | none none_ keeps inv run =>
    obtain ⟨-, -, -, zones⟩ := DnsResponderLookupExact.keeps_rows MI keeps
    exact nxdomain_full law (onStage keeps inv (Nat.le_add_right ..)) (zones ▸ isZone) (soaOwed_keeps keeps ▸ noStar none_) run
  | full encloser view short =>
    refine .full saying.due fun _ => ?_
    obtain ⟨size, stage, large⟩ := saying.room.stage
    have := stage _ view
    have := saying.staged
    have := occupied_long saying.good encloser.held
    have := (valid_star named.1 encloser.pos encloser.le).2
    have := (valid_star named.1 encloser.pos encloser.le).1.2
    rw [← flat_length] at this
    omega
  | star encloser isHeld staged run =>
    obtain ⟨valid, -⟩ := valid_star named.1 encloser.pos encloser.le
    have short := valid.2
    rw [← flat_length] at short
    obtain ⟨_, rfl⟩ := staged.stage
    obtain ⟨_, rfl, grown⟩ := staged.staged
    exact star_full law (onStage staged.moves.keeps staged.inv (by simp only [grown]; omega)) staged.named staged.star valid isZone olds
      ((star _ encloser isHeld).keeps staged.moves.keeps) run

end DnsResponderFull
