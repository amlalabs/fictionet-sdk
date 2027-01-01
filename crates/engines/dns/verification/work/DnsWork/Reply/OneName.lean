import DnsWork.Reply.Absent
import DnsWork.Reply.Among
import DnsWork.Reply.Dname
import DnsWork.Reply.Negative
import DnsWork.Reply.Referral
import DnsWork.Scans.BestZone
import DnsWork.Scans.DnameAbove
import DnsWork.Scans.DsZone
import DnsWork.Scans.FirstAt
import DnsWork.Tables.Zones
import FictionetEngineDnsCounted.responder_resolve_Server_one_name

/-! # The work of one name

The zone of the name is looked for, and the cut above it. Then the records of the name are given, or a referral, or that there is no such name. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt
open DnsResponderLookupNegative (AInv NameIs)
open DnsResponderLookupReturns (NameHere)
open DnsResponderFull (Seats)
open DnsEffect.Responder
open Counted (Bounded Goes)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {answer : List Dns.RR} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}

theorem answers_le {phase : responder.resolve.Part} (inv : AInv MI config held phase answer s rp) {most : Nat} (seats : Seats MI s most) :
    rp.answers.val ≤ most + 1 := by
  obtain ⟨_, rows⟩ := inv.rows
  obtain ⟨_, _, built⟩ := rows.built
  obtain ⟨_, view, length⟩ := seats
  obtain rfl := DnsEffect.Lib.ok_inj (built.sections_ref.symm.trans view)
  have := built.sections_fit
  omega

/-- The work of one name, but for the search for its zone, and but for the look for hosts when it is the last. -/
@[irreducible] def nameWork (s : responder.Server M Z R B O S X) (most : Nat) : Nat :=
  249_000 * s.records_len.val + 1927 * s.zones_len.val + 1796 * s.blocked_len.val + 3892 * (most + 1) + 28_000

/-- `search` is the work to find the zone that answers. Only a referral needs the look for hosts of the NS records twice, and it is not tried again. -/
theorem one_name_work (hlaw : DnsResponderArena.MemoryLawful MI) (inv : AInv MI config held .Answer answer s rp)
    (led : ∀ x ∈ answer, x.type.val = Dns.RRType.cname ∨ x.type.val = 39) {most : Nat} (seats : Seats MI s most) {at_ len : Usize} {n : Dns.Name}
    (named : NameIs MI s rp at_ len n) (first : Bool) (ask : responder.Ask) (all : Bool) {search last : Nat}
    (zoned : ∀ stage best, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage →
      responder.store.Server.best_zone MI s stage at_ rp.qclass = ok (some best) →
      Bounded (Counted.responder.resolve.Server.ds_zone MI s best rp.qtype at_) search)
    (node : lastSteps MI s rp most ≤ last)
    (refer : (∀ kind, rp.any ≠ .One (some kind)) → 2 * (1810 * (most + 1) + hostWork MI s most 1) + 20 ≤ last) :
    Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.one_name MI s rp at_ len first ask))
      (nameWork s most + search + if all then last else 0) := by
  have tables := names_end hlaw inv.good
  have rows := rows_copied hlaw inv.good
  have few := answers_le inv seats
  have ends stage view := (NameHere.staged named.1 (named.2.2 stage view)).ends
  have zones := zones_le_records inv.good
  have answered (z : Usize) (isZone : z.val < s.zones_len.val) (aa : Bool) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.node MI s { rp with aa := aa } z at_ len))
        (71_100 * s.records_len.val + 1810 * most + 2800 + if all then last else 0) := by
    refine (node_work hlaw (inv.head _ aa _) led seats isZone named.1 named.2.2 len all).mono ?_
    split
    · exact Nat.add_le_add_left node _
    · rfl
  have missing (z : Usize) (isZone : z.val < s.zones_len.val) (aa : Bool) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.absent MI s { rp with aa := aa } z at_ len ask))
        (218_800 * s.records_len.val + 1796 * s.blocked_len.val + 34_900 + (1810 * most + 2720) + if all then last else 0) := by
    refine (absent_work hlaw (inv.head _ aa _) led seats isZone named ask all).mono ?_
    split
    · unfold starSteps
      unfold lastSteps at node
      dsimp only
      omega
    · omega
  have moved (d : Usize) (inUse : d < s.records_len) (aa : Bool) :
      Bounded (Counted.ending (Goes all) (Counted.responder.resolve.Server.dname MI s { rp with aa := aa } d at_ len))
        (2610 * rp.answers.val + 68_000) :=
    (dname_work hlaw (inv.head _ aa _) led inUse named.1 named.2.2 len).ending
  have referred {z cut : Usize}
      {rest : _ → Counted.C (core.result.Result responder.resolve.Step responder.resolve.Full × responder.Server M Z R B O S X × _)}
      (inUse : cut.val < s.records_len.val) (more : ∀ kind, rp.any ≠ .One (some kind)) (free : ∀ out, Bounded (rest out) 0)
      (never : ∀ out r c, (rest out).run = ok (r, c) → ∀ a l, r.1 ≠ .Ok (.Next a l)) :
      Bounded (Counted.ending (Goes all) (Counted.C.bind (Counted.responder.resolve.Server.referral MI s rp z cut) rest))
        (67_200 * s.records_len.val + if all then last else 0) := by
    refine (Bounded.stops all (Bounded.bind_le (referral_work hlaw inv led seats z inUse) free le_rfl) fun r c run => ?_).mono ?_
    · obtain ⟨_, _, _, _, ran, -⟩ := Counted.run_bind_inv_explicit run
      exact never _ _ _ ran
    · have := refer more
      split <;> omega
  have searched {stage best c} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
      (isBest : (Counted.responder.store.Server.best_zone MI s stage at_ rp.qclass).run = ok (some best, c)) :=
    zoned stage best view ((Counted.responder.store.Server.best_zone.erase ..).mpr ⟨_, isBest⟩)
  have inZones {stage best z c c'} (isBest : (Counted.responder.store.Server.best_zone MI s stage at_ rp.qclass).run = ok (some best, c))
      (found : (Counted.responder.resolve.Server.ds_zone MI s best rp.qtype at_).run = ok (z, c')) : z.val < s.zones_len.val :=
    ds_zone_lt MI best (best_zone_lt MI hlaw inv.good _ _ _ _ ((Counted.responder.store.Server.best_zone.erase ..).mpr ⟨_, isBest⟩)) _ _ _
      ((Counted.responder.resolve.Server.ds_zone.erase ..).mpr ⟨_, found⟩)
  have cutIn {stage z cut c} (isCut : (Counted.responder.store.Server.cut_of MI s z stage at_).run = ok (some cut, c)) :
      cut.val < s.records_len.val :=
    DnsResponderLookupTail.cut_lt MI ((Counted.responder.store.Server.cut_of.erase ..).mpr ⟨_, isCut⟩)
  have dnameIn {stage z d c} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage)
      (above : (Counted.responder.store.Server.dname_above MI s z stage at_).run = ok (some d, c)) : d.val < s.records_len.val := by
    obtain ⟨_, starts⟩ := drop_of_at (named.2.2 stage view)
    obtain ⟨inRows, -⟩ := dname_above_some MI hlaw inv.good z stage at_ n _ named.1 starts d
      ((Counted.responder.store.Server.dname_above.erase ..).mpr ⟨_, above⟩)
    rwa [recordRows_length MI (inv.good.toW MI none)] at inRows
  unfold Counted.responder.resolve.Server.one_name nameWork
  generalize (if all then last else 0) = last' at answered missing referred ⊢
  bound_walk_by first | (refine (referred ?_ ?_ (fun _ => ?_) (fun out _ _ ran => ?_)).mono ?_) | ending_step
  all_goals try have inUse := inZones (by assumption) (by assumption)
  all_goals try have inUse := cutIn (by assumption)
  all_goals try have inUse := dnameIn (by assumption) (by assumption)
  all_goals clear answered missing moved referred searched inZones cutIn dnameIn
  all_goals bound_prep
  all_goals try scalar_tac
  · intro kind one
    simp_all [Counted.C.run, Counted.C.pure]
  · intro a l next
    subst next
    obtain ⟨_ | ⟨⟨⟩⟩, _, _⟩ := out <;>
      simp [Resolve.branch_ok, Resolve.branch_err, Resolve.residual_err, Counted.C.run, Counted.C.bind, Counted.C.pure, Counted.lift] at ran

end DnsWork
