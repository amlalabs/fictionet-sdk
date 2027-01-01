import DnsEngine.Lemmas.Responder.Lookup.Returns.LookedUp
import DnsEngine.Lemmas.Responder.Lookup.Sets.AWalk2
import DnsEngine.Lemmas.Responder.Lookup.Sets.Passes
import DnsWork.Names.Here
import DnsWork.Reply.Wanted

/-! # The hosts that the records of a reply name

A pass over the answer and the authority section looks for each host once. When it comes to a record whose host it looked for before,
`looked_up` says so. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupReturns DnsResponderLookupSets
open DnsResponderLookupExact (StagedName)
open DnsEffect.Responder.Resolve (LookedUp.At looked_up_effect Addresses.wantedOf)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
  {phase : responder.resolve.Part} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs}

/-- The record `x` names `host`, and `pick` takes it. `six` says whether AAAA records are wanted too. -/
def Names (pick : responder.resolve.Pick) (x : Dns.RR) (host : Dns.Name) (six : Bool) : Prop :=
  Dns.additionalTarget x = some (host, six) ∧ PickOk pick x host

/-- The TYPEs whose data names a host: NS, MD, MF, MB, MX and SRV. -/
def hostTypes : Finset Nat := {2, 3, 4, 7, 15, 33}

theorem Names.type (built : Built MI s rp L)
    {pick : responder.resolve.Pick} {x : Dns.RR} (mem : x ∈ L.an ++ L.ns) {host : Dns.Name} {six : Bool} (names : Names pick x host six) :
    x.type.val ∈ hostTypes := by
  by_contra other
  exact nomatch names.1.symm.trans (built_target built mem (noTarget_of rfl (by simpa [hostTypes] using other)))

/-- What `wanted` finds for a record that stands for `x`: no host, or the place of its host in the stage. -/
def Found (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (pick : responder.resolve.Pick) (x : Dns.RR) : Option (Usize × Bool) → Prop
  | none => ∀ host six, ¬ Names pick x host six
  | some (target, six) => ∃ host, Names pick x host six ∧ host.Valid ∧ StagedName MI s rp target host

/-- Record `n` of the reply is in the stage. -/
theorem row_flat (built : Built MI s rp L) {n : Usize} (inReply : n.val < (L.an ++ L.ns).length)
    {record : fictionet_proto_dns.dns_message.Record} (read : responder.write.Server.row MI s n = ok record) {stage : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok stage) :
    DnsResponderFinish.RowFlat (stage.val.take rp.staged.val) record (L.an ++ L.ns)[n.val] := by
  obtain ⟨_, rows, at_⟩ := id built
  obtain ⟨inRows, _, flat⟩ := row_of_secs view at_.sections_ref built n.val (by rwa [List.length_append] at inReply)
  rwa [← DnsEffect.Lib.ok_inj (read.symm.trans (DnsResponderFinish.row_spec MI s rows at_.sections_ref n inRows))] at flat

/-- The names that a walk over the reply reads in record `n` end within 255 octets. -/
theorem host_ends (built : Built MI s rp L) {n : Usize} (inReply : n.val < (L.an ++ L.ns).length)
    {record : fictionet_proto_dns.dns_message.Record} (read : responder.write.Server.row MI s n = ok record) : HostEnds MI s record where
  owner _ _ _ view _ := have flat := row_flat built inReply read view; (NameHere.staged flat.name_valid flat.name_at).ends
  host _ _ _ _ view target :=
    have ⟨_, _, valid, staged⟩ := target_name (row_flat built inReply read view) ((Counted.responder.resolve.target.erase ..).mpr ⟨_, target⟩)
    (NameHere.staged valid staged).ends

/-- Record `n` of the reply, and the host that it names. -/
theorem row_host (inv : Inv MI config held phase s rp) (built : Built MI s rp L) {n stop : Usize} (inReply : n.val < (L.an ++ L.ns).length)
    (lt : n.val < stop.val)
    {record : fictionet_proto_dns.dns_message.Record} (read : responder.write.Server.row MI s n = ok record) :
    (L.an ++ L.ns)[n.val].type.val = record.kind.val ∧ (L.an ++ L.ns)[n.val].rclass.val = record.class.val ∧
      ∀ pick found, responder.resolve.Server.wanted MI s record pick = ok found → Found MI s rp pick (L.an ++ L.ns)[n.val] found := by
  obtain ⟨stage, rows, at_⟩ := id built
  have flat := row_flat built inReply read at_.stage_ref
  refine ⟨flat.type_eq, flat.class_eq, fun pick found run => ?_⟩
  obtain ⟨_, x, here⟩ := row_at (stop := stop) inv lt (by rwa [← at_.answers_len, ← at_.authorities_len, ← List.length_append])
  obtain rfl := DnsEffect.Lib.ok_inj (here.read.symm.trans read)
  obtain rfl := DnsEffect.Lib.ok_inj ((here.wanted pick).symm.trans run)
  have target := here.target at_.stage_ref
  match x with
  | none =>
    have noTarget : Dns.additionalTarget _ = none := target_name flat target
    exact fun host six names => by simp [Names, noTarget] at names
  | some (t, six, inside) =>
    obtain ⟨host, isTarget, valid, staged, taken⟩ := taken_of flat pick target fun ns => here.below at_.stage_ref ns
    unfold Addresses.wantedOf
    rw [Option.filter_some]
    split
    · next takes => exact ⟨host, ⟨isTarget, taken.mp takes⟩, valid, DnsResponderLookupReferral.stagedName_of MI at_.stage_ref staged⟩
    · next leaves =>
      rintro host' six' ⟨isTarget', picked⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (isTarget.symm.trans isTarget'))
      exact leaves (taken.mpr picked)

/-- After `looked_up` says no, no earlier record of the same TYPE and class names the host. -/
theorem fresh_host (inv : Inv MI config held phase s rp) (built : Built MI s rp L)
    {first n : Usize} (inReply : n.val ≤ (L.an ++ L.ns).length) {pick : responder.resolve.Pick} {record : fictionet_proto_dns.dns_message.Record}
    {target : Usize} {host : Dns.Name} (valid : host.Valid) (staged : StagedName MI s rp target host)
    (fresh : responder.resolve.Server.looked_up MI s first n pick record target = ok false) (m : Usize) (low : first.val ≤ m.val) (lt : m.val < n.val)
    (type : (L.an ++ L.ns)[m.val].type.val = record.kind.val) (cls : (L.an ++ L.ns)[m.val].rclass.val = record.class.val) {host' : Dns.Name}
    {six : Bool} (names : Names pick (L.an ++ L.ns)[m.val] host' six) : ¬ Dns.Name.Equiv host' host := by
  have past : LookedUp.At MI s pick record target m false :=
    (((looked_up_effect ..).mp fresh).firstHit.resolve_left fun ⟨_, hit⟩ => Bool.false_ne_true hit.answer.1).2 m low lt
  cases past with
  | other read other =>
    obtain ⟨type', cls', -⟩ := row_host inv built (lt.trans_le inReply) lt read
    exact absurd ⟨UScalar.eq_of_val_eq (type'.symm.trans type), UScalar.eq_of_val_eq (cls'.symm.trans cls)⟩ other
  | notTaken read _ wanted => exact absurd names ((row_host inv built (lt.trans_le inReply) lt read).2.2 pick _ wanted _ _)
  | target read _ wanted view same =>
    obtain ⟨_, ⟨isTarget, -⟩, valid', staged'⟩ := (row_host inv built (lt.trans_le inReply) lt read).2.2 pick _ wanted
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (isTarget.symm.trans names.1))
    obtain ⟨_, here⟩ := (NameHere.staged valid (staged _ view)).starts
    obtain ⟨_, here'⟩ := (NameHere.staged valid' (staged' _ view)).starts
    obtain ⟨_, run, equal⟩ := DnsEngineNames.zones_same_name_rfc _ _ _ _ _ _ _ _ valid' valid here' here
    obtain rfl := DnsEffect.Lib.ok_inj (run.symm.trans same)
    simpa using equal.not

end DnsWork
