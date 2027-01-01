import DnsWork.Reply.Addresses
import DnsWork.Tables.Short
import FictionetEngineDnsCounted.responder_resolve_Server_referral_loop

/-! # The work of a referral

The NS records of the cut go in the authority section. Then two passes look for the addresses of the servers that they name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (AInv)
open DnsResponderFull (Seats)
open DnsResponderLookupFrame (Keeps)
open Counted (Bounded uscalar_add_ok)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {start s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

/-- A referral that began on `start`. The records that name hosts are NS records. -/
structure Referring (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (start s : responder.Server M Z R B O S X) (rp : responder.write.Reply) : Prop where
  inv : Inv MI config held .Authority s rp
  types : ∀ L, Built MI s rp L → ∀ x ∈ L.an ++ L.ns, x.type.val ∈ hostTypes → x.type.val ∈ ({2} : Finset Nat)
  keeps : Keeps MI 0 start s

theorem Referring.first {answer : List Dns.RR} (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) : Referring MI config held s s rp where
  inv := inv.toInv.mono (by simp [rank])
  types L built x mem host := by
    obtain ⟨_, rows⟩ := inv.rows
    obtain rfl := DnsResponderLookupNegative.built_unique built rows.built
    rw [rows.isOpen.1, List.append_nil, rows.an] at mem
    rcases led x mem with type | type <;> simp [type, hostTypes, Dns.RRType.cname] at host
  keeps := .refl MI 0 s

theorem Referring.ns (hlaw : DnsResponderArena.MemoryLawful MI) (referring : Referring MI config held start s rp) {i : Usize}
    (lt : i.val < s.records_len.val) {row : responder.RecordRow} (read : responder.store.Server.record MI s i = ok row)
    (kind : row.kind = responder.store.NS) {d : Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (run : responder.resolve.Server.add MI s rp .Authority i .Own = ok (.Ok d, s', rp')) : Referring MI config held start s' rp' := by
  obtain ⟨inv, types, keeps⟩ := referring
  obtain ⟨L, rows⟩ := inv.rows
  have kept := add_inv MI hlaw inv .Authority le_rfl i .Own [] lt nofun (addrRow_low _ (by simp [rank])) run
  obtain ⟨inRows, y, added⟩ := (add_built MI hlaw inv.good rp L .Authority i .Own [] lt rows.built rows.isOpen nofun run).on_ok d rfl
  refine ⟨(kept.on_ok d rfl).1, fun L' built x mem host => ?_, keeps.trans (kept.moves.keeps.mono (Nat.zero_le _))⟩
  obtain rfl := DnsResponderLookupNegative.built_unique built added.built
  rcases List.mem_append.mp mem with mem | mem
  · exact types L rows.built x (List.mem_append_left _ mem) host
  · rcases List.mem_append.mp mem with mem | mem
    · exact types L rows.built x (List.mem_append_right _ mem) host
    · obtain rfl := List.mem_singleton.mp mem
      obtain ⟨_, read'⟩ := record_ok_row MI hlaw s inv.good.sizes.records i lt
      obtain rfl := DnsEffect.Lib.ok_inj (read.symm.trans read')
      rw [show y.type = _ from (rrOf_fields added.rr).1, fin16_val, kind]
      simp [DnsEffect.Responder.Store.NS_val]

theorem referral_loop_work (hlaw : DnsResponderArena.MemoryLawful MI) {rp : responder.write.Reply} (referring : Referring MI config held start s rp)
    {most : Nat} (seats : Seats MI start most) (z : Usize) {owner : Usize}
    (named : ∀ o c, (Counted.responder.store.Server.octets MI start).run = ok (o, c) → Ends o owner.val 255) (i : Usize) :
    Bounded (Counted.responder.resolve.Server.referral_loop MI s rp z owner i)
      ((start.records_len.val - i.val) * 67_200 + (2 * (1810 * (most + 1) + hostWork MI start most 1) + 10)) := by
  refine Bounded.walk (n := start.records_len) (found := (s, rp)) (turns := fun (now : responder.Server M Z R B O S X × responder.write.Reply) =>
      Counted.responder.resolve.Server.referral_loop MI now.1 now.2 z owner)
    (fun now _ => Referring MI config held start now.1 now.2)
    (fun _ i => (start.records_len.val - i.val) * 67_200 + (2 * (1810 * (most + 1) + hostWork MI start most 1) + 10))
    (fun ⟨s, rp⟩ i referring go => ?_) referring
  replace go lt s rp next (step : i + 1#usize = ok next) := go lt (s, rp) next (uscalar_add_ok step)
  dsimp only at referring go ⊢
  obtain ⟨-, -, rowsLen, -⟩ := DnsResponderLookupExact.keeps_rows MI referring.keeps
  replace named : ∀ o c, (Counted.responder.store.Server.octets MI s).run = ok (o, c) → Ends o owner.val 255 := by
    obtain ⟨_, _, rfl, -⟩ := referring.keeps
    exact named
  rw [Counted.responder.resolve.Server.referral_loop.eq_def]
  by_cases lt : i < s.records_len
  · replace go := go (by scalar_tac)
    have short row c := (rows_copied hlaw referring.inv.good).row i row c lt
    have grown {row c d s' rp' r c'} (read : (Counted.responder.store.Server.record MI s i).run = ok (row, c))
        (isNs : (decide (row.zone = z) && decide (row.kind = responder.store.NS)) = true)
        (run : (Counted.responder.resolve.Server.add MI s rp .Authority i .Own).run = ok ((r, s', rp'), c'))
        (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d)) : Referring MI config held start s' rp' :=
      referring.ns hlaw lt ((Counted.responder.store.Server.record.erase ..).mpr ⟨_, read⟩) (by simp_all)
        (goes_on more ▸ (Counted.responder.resolve.Server.add.erase ..).mpr ⟨_, run⟩)
    rw [ite_eq_left lt]
    bound_done
  · obtain ⟨inv, types, keeps⟩ := referring
    obtain ⟨L, rows⟩ := inv.rows
    have within {stop} (is : rp.answers + rp.authorities = ok stop) : stop.val ≤ (L.an ++ L.ns).length := by
      obtain ⟨_, _, built⟩ := rows.built
      rw [uscalar_add_ok is, List.length_append, built.answers_len, built.authorities_len]
    have glue {stop} (is : rp.answers + rp.authorities = ok stop) := addresses_work (first := rp.answers) hlaw inv .Glue (by simp [rank, pickPart])
      (seats.keeps keeps) rows.built (within is) (types L rows.built)
    have others {stop r s' rp' c d} (is : rp.answers + rp.authorities = ok stop)
        (run : (Counted.responder.resolve.Server.addresses MI s rp rp.answers stop .Glue).run = ok ((r, s', rp'), c))
        (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d)) :
        Bounded (Counted.responder.resolve.Server.addresses MI s' rp' rp.answers stop .NotGlue)
            (1810 * (most + 1) + hostWork MI start most 1 + 1) := by
      obtain ⟨inv, same, keeps⟩ := Pass.ends hlaw ((DnsEffect.Responder.Resolve.addresses_effect ..).mp
        ((Counted.responder.resolve.Server.addresses.erase ..).mpr ⟨_, run⟩)) (goes_on more) (start := start)
        ⟨inv.mono (by simp [rank, pickPart]), fun L' built => by rw [DnsResponderLookupNegative.built_unique built rows.built], keeps⟩
      obtain ⟨L', rows'⟩ := inv.rows
      have work := addresses_work (kinds := {2}) (first := rp.answers) hlaw inv .NotGlue (by simp [rank, pickPart]) (seats.keeps keeps) rows'.built
        (by rw [same L' rows'.built]; exact within is) (by rw [same L' rows'.built]; exact types L rows.built)
      rwa [hostWork_keeps keeps] at work
    rw [hostWork_keeps keeps, Finset.card_singleton] at glue
    rw [ite_eq_right lt]
    bound_done

theorem referral_work (hlaw : DnsResponderArena.MemoryLawful MI) {answer : List Dns.RR} (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {most : Nat} (seats : Seats MI s most) (z : Usize) {cut : Usize}
    (inUse : cut < s.records_len) :
    Bounded (Counted.responder.resolve.Server.referral MI s rp z cut)
      (s.records_len.val * 67_200 + (2 * (1810 * (most + 1) + hostWork MI s most 1) + 20)) := by
  have tables := names_end hlaw inv.good
  replace inv := inv.head responder.write.NOERROR rp.aa rp.blocked
  have loop {row c} (read : (Counted.responder.store.Server.record MI s cut).run = ok (row, c)) :=
    referral_loop_work hlaw (.first inv led) seats z (fun o c' octets => tables.owner cut row c o c' inUse read octets) 0#usize
  unfold Counted.responder.resolve.Server.referral
  bound_done

end DnsWork
