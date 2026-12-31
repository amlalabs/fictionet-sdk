import DnsEngine.Lemmas.Responder.Lookup.Full.Addresses
import DnsEngine.Lemmas.Responder.Lookup.Full.Scan

/-! # `referral` fails only when too many records are demanded

A name below a zone cut gets the NS RRs of the cut in the authority section, and the addresses of their servers (RFC 1034, section 4.3.2, step 3b). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderLookupBuilt DnsResponderLookupExact DnsResponderLookupSets
open DnsResponderLookupReferral DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {demand : Demand}
  {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {z : Usize}

/-- The NS RRs of the cut `top` are demanded. -/
def CutOwed (MI : responder.Memory M Z R B O S X) (demand : Demand) (s : responder.Server M Z R B O S X) (z : Usize) (top : Dns.Name) : Prop :=
  ∀ y ∈ zoneRRs MI s z.val, y.type.val = Dns.RRType.ns → Dns.Name.Equiv y.name top → demand.authority y

theorem CutOwed.keeps {top : Dns.Name} {k : Nat} (keeps : Keeps MI k s s') (owed : CutOwed MI demand s z top) : CutOwed MI demand s' z top := by
  obtain ⟨rows, octets, -⟩ := keeps_rows MI keeps
  unfold CutOwed zoneRRs
  rw [rows, octets]
  exact owed

theorem referral_walk_full (law : DnsResponderArena.MemoryLawful MI) {owner len i : Usize} {top : Dns.Name}
    {r : core.result.Result Unit responder.resolve.Full} (walk : Referral.Walk MI z owner s rp i r s' rp')
    (saying : Saying MI config most demand .Authority L s rp 0) (named : NameAt (octetsOf MI s) s.octets_len.val owner.val len.val top)
    (seen : ∀ x ∈ L.ns, ∃ j < i.val, ZoneRow MI s z j x) (owed : CutOwed MI demand s z top) (addresses : demand.Addresses (UsableNow MI s)) :
    Comes most demand (fun _ => Ends MI s' rp') r := by
  -- a row of the cut that the walk comes to is an RR that is demanded and not there
  have next {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} {i : Usize} {row : responder.RecordRow}
      {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} {r : core.result.Result Usize responder.resolve.Full}
      (saying : Saying MI config most demand .Authority L s rp 0) (named : NameAt (octetsOf MI s) s.octets_len.val owner.val len.val top)
      (seen : ∀ x ∈ L.ns, ∃ j < i.val, ZoneRow MI s z j x) (owed : CutOwed MI demand s z top) (cut : Referral.Cut MI s z owner i row true)
      (add : responder.resolve.Server.add MI s rp .Authority i .Own = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ y, ZoneRow MI s z i.val y ∧ Moves MI rp.staged.val s rp s1 rp1 ∧
        Saying MI config most demand .Authority (L.add .Authority y) s1 rp1 0) r := by
    have good := saying.good
    obtain ⟨inUse, y, read, rowOk⟩ := row_view MI law (good.toW MI none) i cut.lt
    obtain ⟨zone, kind, atTop⟩ := (cut_iff MI law good named cut inUse rowOk.rr).mp rfl
    have row : ZoneRow MI s z i.val y := ⟨inUse, zone, rowOk.rr⟩
    have type : y.type.val = Dns.RRType.ns := by rw [(rrOf_fields rowOk.rr).1, fin16_val, kind, DnsEffect.Responder.Store.NS_val]; rfl
    obtain ⟨-, -, fits, -⟩ := (rowOk_rrFits rowOk good.sizes.octets).1
    obtain ⟨target, is, valid⟩ := ns_rdata type fits
    have := owner_short rowOk
    have := target_short rowOk good.sizes.octets valid (by rw [is]; rfl)
    have new : ∀ x ∈ L.ns, ¬ Dns.SameRR x y := fun x mem => by
      obtain ⟨j, before, _, zone', rr'⟩ := seen x mem
      exact DnsResponderLookupNoDup.nodup_rows MI good before inUse (zone'.trans zone.symm) rr' rowOk.rr
    cases saying.add law le_rfl (owner := .Own) (m := y.name) (extra' := 0) read rowOk cut.lt (fun _ _ is => nomatch is)
      (.authority (owed y row.held type atTop) new) (by simp only [ownerLen]; omega) (Nat.zero_le _) add with
    | on one => exact .on ⟨y, row, one⟩
    | full due many => exact .full due many
  -- the addresses that the records ask for, glue first
  have glue {s1 : responder.Server M Z R B O S X} {rp1 : responder.write.Reply} {L : Secs} {start stop : Usize}
      {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {r : core.result.Result Unit responder.resolve.Full}
      (saying : Saying MI config most demand .Authority L s rp 0) (addresses : demand.Addresses (UsableNow MI s))
      (stops : stop.val = rp.answers.val + rp.authorities.val) (run : responder.resolve.Server.addresses MI s rp start stop .Glue = ok (r, s1, rp1)) :
      Comes most demand (fun _ => ∃ L', Beside MI config most demand .Glue 0 L s rp s1 rp1 L' ∧ stop.val ≤ L'.an.length + L'.ns.length) r := by
    obtain ⟨_, _, built⟩ := saying.built
    have inside : stop.val ≤ L.an.length + L.ns.length := by have := built.answers_len; have := built.authorities_len; omega
    have nothing : addressData MI s L = 0 := addressData_none (by rw [saying.isOpen.1, saying.isOpen.2]; rfl)
    cases addresses_full law (pick := .Glue) (extra := 0) { saying with isOpen := saying.isOpen.2, staged := by have := saying.staged; omega }
      (Nat.zero_le _) inside addresses run with
    | on one =>
      obtain ⟨L', one⟩ := one
      exact .on ⟨L', one, by rw [one.answer, one.authority]; exact inside⟩
    | full due many => exact .full due many
  induction walk generalizing L with
  | pass _ step _ ih => exact ih saying named (fun x mem => let ⟨j, lt, row⟩ := seen x mem; ⟨j, by omega, row⟩) owed addresses
  | added cut add step _ ih =>
    cases next saying named seen owed cut add with
    | on one =>
      obtain ⟨y, row, moves, saying⟩ := one
      have keeps := moves.keeps
      refine ih saying ?_ (fun x mem => ?_) (owed.keeps keeps) (usableNow_keeps keeps ▸ addresses)
      · obtain ⟨_, _, rfl, -⟩ := keeps
        exact named
      · obtain ⟨_, _, rfl, -⟩ := keeps
        rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨j, lt, row⟩ := seen x mem
          exact ⟨j, by omega, row⟩
        · exact ⟨_, by omega, List.mem_singleton.mp mem ▸ row⟩
  | full cut add =>
    cases next saying named seen owed cut add with
    | full due many => exact .full due many
  | glueFull _ stops run =>
    cases glue saying addresses stops run with
    | full due many => exact .full due many
  | tail _ stops run others =>
    cases glue saying addresses stops run with
    | on one =>
      obtain ⟨L1, one, inside⟩ := one
      cases addresses_full law (pick := .NotGlue) (extra := 0) { one.saying with isOpen := trivial } (Nat.zero_le _) inside
        (usableNow_keeps one.moves.keeps ▸ addresses) others with
      | on two =>
        obtain ⟨L2, two⟩ := two
        exact .on (two.saying.ends (by rw [Nat.zero_add]; exact (addressData_le L2).trans (by omega)))
      | full due many => exact .full due many

/-- A name below the cut whose NS row is `c`. -/
theorem referral_full (law : DnsResponderArena.MemoryLawful MI) (saying : Saying MI config most demand .Answer L s rp 0) {c : Usize}
    {inUse : c.val < (recordRows MI s).length} {top : Dns.RR} (rr : rrOf (octetsOf MI s) (recordRows MI s)[c.val] = some top)
    (owed : CutOwed MI demand s z top.name) (addresses : demand.Addresses (UsableNow MI s)) {r : core.result.Result Unit responder.resolve.Full}
    (run : responder.resolve.Server.referral MI s rp z c = ok (r, s', rp')) : Comes most demand (fun _ => Ends MI s' rp') r := by
  cases (referral_effect ..).mp run with
  | mk read walk =>
    obtain ⟨_, _, read', rowOk⟩ := row_view MI law (saying.good.toW MI none) c (recordRows_length MI (saying.good.toW MI none) ▸ inUse)
    obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
    obtain rfl := Option.some.inj (rr.symm.trans rowOk.rr)
    exact referral_walk_full law walk { saying with
      built := saying.built.withHead rfl rfl rfl rfl rfl rfl, isOpen := saying.isOpen.2, staged := saying.staged } rowOk.owner
      (by simp [saying.isOpen.1]) owed addresses

end DnsResponderFull
