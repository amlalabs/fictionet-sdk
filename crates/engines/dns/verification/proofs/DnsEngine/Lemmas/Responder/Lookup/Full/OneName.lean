import DnsEngine.Lemmas.Responder.Lookup.Chain.Next
import DnsEngine.Lemmas.Responder.Lookup.Chain.OneSpeaker
import DnsEngine.Lemmas.Responder.Lookup.Full.Absent
import DnsEngine.Lemmas.Responder.Lookup.Full.Dname
import DnsEngine.Lemmas.Responder.Lookup.Full.FromAsks
import DnsEngine.Lemmas.Responder.Lookup.Full.Kept
import DnsEngine.Lemmas.Responder.Lookup.Full.Node
import DnsEngine.Lemmas.Responder.Lookup.Full.Referral
import DnsEngine.Lemmas.Responder.Lookup.Misc.Ttl

/-! # One name fails only when too many records are demanded

`one_name` finds the zone of a name and then takes one of the steps that the files beside this one are about. When what the name asks for is demanded
(`Asks`), each step puts its records in the reply, or too many are demanded. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupNegative DnsResponderLookupChain
open DnsResponderLookupSets DnsResponderLookupExact
open DnsEffect.Responder.Resolve
open DnsResponderLookupMisc (Kind not_copied)
open DnsResponderLookupAbsent (not_covered)

set_option autoImplicit false

namespace DnsResponderFull

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {most : Nat} {demand : Demand}
  {held : List Dns.RR} {zones : List HeldZone} {q : Dns.Message} {qn : Dns.Question} {visited : List Dns.Name} {m : Dns.Name} {first : Bool}
  {L : Secs} {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {at_ len : Usize}

/-- The AA bit and the RCODE take no room. -/
theorem Saying.head {part : responder.resolve.Part} {extra : Nat} (saying : Saying MI config most demand part L s rp extra) (rcode : U16)
    (aa blocked : Bool) : Saying MI config most demand part L s { rp with rcode, aa, blocked } extra :=
  { saying with built := saying.built.withHead rfl rfl rfl rfl rfl rfl, staged := saying.staged }

theorem one_name_full (law : DnsResponderArena.MemoryLawful MI) (one : q.question = [qn]) (saying : Saying MI config most demand .Answer L s rp 0)
    (inv : WalkInv MI config held zones q qn visited L.an m first s rp at_ len) (kinds : ∀ x ∈ L.an, Kind held zones L.an x)
    (asks : Asks demand zones (UsableNow MI s) q qn rp.any m) {ask : responder.Ask}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    (run : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    Comes most demand (After MI config most demand s' rp') r := by
  have good := saying.good
  have ends {rcode : U16} {aa blocked : Bool} := (saying.head rcode aa blocked).ends (Nat.zero_le _)
  -- the name is not the one of a CNAME that was followed
  have fresh {st : Slice U8} {zone : Option Usize} (look : OneName.Look MI s rp at_ first st zone) :
      ∀ x ∈ L.an, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m := by
    obtain ⟨followed, noLoop, -, -⟩ := look
    refine inv.fresh MI law ?_
    cases first
    · exact .inr (by simpa [loopB, followed] using noLoop)
    · exact .inl rfl
  have lt {z : Usize} (inUse : z.val < (zoneRows MI s).length) : z.val < s.zones_len.val := zoneRows_length MI (good.toW MI none) ▸ inUse
  have rules {z : Usize} (inUse : z.val < (zoneRows MI s).length) := zone_rules MI good z.val inUse
  -- a name that is in its zone, below no cut
  have uncut {st : Slice U8} {z : Usize} (zoned : OneName.Zoned MI s rp at_ first st z none) :
      ∃ inUse : z.val < (zoneRows MI s).length, (zoneOf MI s z.val (zoneRows MI s)[z.val]).1.Contains m ∧
        SpeaksFor zones q qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) m ∧
        (∀ x ∈ L.an, x.type.val = Dns.RRType.cname → ¬ Dns.Name.Equiv x.name m) ∧
        ∃ rest, (st.val.drop at_.val).map (fun c : Std.U8 => UInt8.ofBitVec c.bv) = m.flat ++ rest := by
    obtain ⟨look, ds, cut⟩ := zoned
    have fresh := fresh look
    obtain ⟨-, -, view, best⟩ := look
    obtain ⟨_, octets⟩ := drop_of_at (inv.named.2.2 _ view)
    obtain ⟨-, inUse, rclass, here⟩ := inzone MI law good view _ _ _ m _ inv.named.1 octets best ds cut
    exact ⟨inUse, here, inv.speaks MI one inUse rclass here (nc_cutnone MI law inv view best ds cut), fresh, _, octets⟩
  -- a name at or below a cut is left to another zone
  have left {st : Slice U8} {z cut : Usize} {atOwner : Bool} (zoned : OneName.Zoned MI s rp at_ first st z (some cut))
      (atCut : responder.resolve.Server.at_cut MI s cut at_ = ok atOwner) (notDs : (rp.qtype = responder.store.DS && atOwner) = false) :
      ∃ (inUse : z.val < (zoneRows MI s).length) (inRows : cut.val < (recordRows MI s).length) (y : Dns.RR) (c : Dns.Name),
        rrOf (octetsOf MI s) (recordRows MI s)[cut.val] = some y ∧ Dns.Name.Equiv y.name c ∧
          LeftAt zones qn (zoneOf MI s z.val (zoneRows MI s)[z.val]) c m := by
    obtain ⟨⟨-, -, view, best⟩, ds, cut⟩ := zoned
    have notDs : ¬ (rp.qtype = responder.store.DS ∧ atOwner = true) := by simpa using notDs
    obtain ⟨-, inUse, inRows, y, c, rr, atName, above⟩ := referral_cut MI law inv view best ds cut atCut notDs
    exact ⟨inUse, inRows, y, c, rr, atName, above.left MI good (nc_referral MI law inv view best ds cut atCut notDs)⟩
  cases (one_name_effect ..).mp run with
  | loop => exact .on ends
  | outsideFirst _ _ outside =>
    obtain ⟨rfl, _, blocked, -, -, rfl⟩ := DnsResponderLookupReferral.outside_eq MI s rp at_ outside
    cases blocked <;> exact .on ends
  | outsideLater => exact .on ends
  | node zoned exists_ node =>
    obtain ⟨inUse, -, speaks, fresh, _, octets⟩ := uncut zoned
    obtain ⟨j, inRows, y, rr, zone, owner⟩ := exists_at_true MI law good _ _ _ m _ inv.named.1 octets exists_
    have exists_ := exists_of_owner (rules inUse) ((DnsResponderStore.mem_zoneRRs MI s _ y).mpr ⟨j, inRows, by rw [zone], rr⟩) owner
    exact node_full law (saying.head _ (aaOf first rp) _) inv.named.1 inv.named.2.2 (lt inUse) fresh
      (asks.owed good speaks (.own (rules inUse) exists_) inv.qtype) node
  | nodata zoned noData isHeld neg =>
    obtain ⟨inUse, -, speaks, -, _, octets⟩ := uncut zoned
    have src := Source.own (qn := qn) (rules inUse) (exists_of MI law good _ inUse _ _ m _ inv.named.1 octets isHeld)
    refine (negative_full law (saying.head _ (aaOf first rp) _) (Nat.zero_le _) (lt inUse)
      (asks.soaOwed speaks ⟨fun x said owner => ?_, src.noDname⟩) neg).done
    obtain ⟨y, mem, owner, -⟩ := src.back x said owner
    obtain ⟨j, inRows, zone, rr⟩ := (DnsResponderStore.mem_zoneRRs MI s _ y).mp mem
    exact exists_at_false MI law good _ _ _ m _ inv.named.1 octets noData j inRows y rr (UScalar.eq_of_val_eq zone) owner
  | absent zoned noData notHeld noDname absent =>
    obtain ⟨inUse, here, speaks, fresh, _, octets⟩ := uncut zoned
    have none_ := not_exists_of MI law good _ inUse _ _ m _ inv.named.1 octets notHeld
    exact absent_full law (saying.head _ (aaOf first rp) _) (inv.ainv.head ..) inv.named (lt inUse)
      (not_copied good fresh (inv.zones ▸ kinds) inUse here none_)
      (fun _ encloser isHeld => asks.owed good speaks (.star (rules inUse) (encloser.covers good isHeld here none_)) inv.qtype)
      (fun noStar => asks.soaOwed speaks (silent_of_none (rules inUse) none_ (not_covered good noStar)
        (no_dname_above MI law good _ inUse _ _ m _ inv.named.1 octets noDname))) absent
  | triedCut zoned atCut notDs tried =>
    -- no zone speaks for the name, so it has no record of the TYPE that is tried
    obtain ⟨_, _, _, _, -, -, left⟩ := left zoned atCut notDs
    refine .full saying.due fun isTried => ?_
    obtain ⟨kind, one⟩ : ∃ kind, rp.any = .One (some kind) := by
      rcases is : rp.any with _ | (_ | kind) <;> simp [DnsEffect.Responder.Resolve.isTried, is] at tried ⊢
    obtain ⟨_, speaks⟩ := (asks.tried isTried kind one).spoken
    exact absurd speaks (left.no_speaker (inv.zones ▸ wellKept_of good))
  | dname zoned _ _ above dname =>
    obtain ⟨inUse, -, speaks, fresh, _, octets⟩ := uncut zoned
    obtain ⟨inRows, y, above⟩ := dname_above_some MI law good _ _ _ m _ inv.named.1 octets _ above
    have mem : y ∈ zoneRRs MI s _ := (DnsResponderStore.mem_zoneRRs MI s _ y).mpr ⟨_, inRows, by rw [above.zone_eq], above.rr_eq⟩
    have type : y.type.val = 39 := by rw [type_val above.rr_eq, above.kind_dname, DNAME_val]
    exact dname_full law (saying.head _ (aaOf first rp) _) (inv.ainv.head ..) inv.named fresh above.kind_dname above.rr_eq
      (asks.answer _ speaks y (.dname mem type above.at_or_below above.ne_name))
      (fun t rdata valid => asks.answer _ speaks _
        (.synthesized mem (synthCname_made type rdata above.at_or_below above.ne_name valid) (eqv_refl _) rfl)) dname
  | dsAtCut zoned atCut isDs node =>
    obtain ⟨look, ds, cut⟩ := zoned
    have fresh := fresh look
    obtain ⟨-, -, view, best⟩ := look
    simp only [Bool.and_eq_true, decide_eq_true_eq] at isDs
    obtain ⟨isDs, rfl⟩ := isDs
    obtain ⟨_, octets⟩ := drop_of_at (inv.named.2.2 _ view)
    obtain ⟨inUse, rclass, -⟩ := dsnode_exempt MI law good q qn one view _ _ _ inv.qclass inv.qtype m _ inv.named.1 octets best ds cut atCut isDs
    obtain ⟨_, c, isCut, same⟩ := found_cut MI law good _ (lt inUse) view _ m _ inv.named.1 octets cut atCut
    obtain ⟨ns, isNs⟩ := ((rules inUse).cuts_ok c isCut).ns
    exact node_full law (saying.head _ (aaOf first rp) _) inv.named.1 inv.named.2.2 (lt inUse) fresh
      (asks.owed good (inv.speaksDs MI law view cut atCut isDs inUse rclass) (.own (rules inUse) (exists_of_owner (rules inUse) isNs.mem
        (isNs.owner.trans same))) inv.qtype) node
  | referral zoned atCut notDs _ ref =>
    obtain ⟨_, _, _, c, rr, atName, left⟩ := left zoned atCut notDs
    exact (referral_full law saying rr (fun r mem type owner => asks.referral _ c left r mem type (owner.trans atName)) asks.addresses ref).done

end DnsResponderFull
