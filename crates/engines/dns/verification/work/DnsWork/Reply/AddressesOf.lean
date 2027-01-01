import DnsEngine.Lemmas.Responder.Lookup.Referral.Rows
import DnsEngine.Lemmas.Responder.Lookup.Returns.ReplyRows
import DnsWork.Reply.Add
import DnsWork.Reply.Among
import DnsWork.Reply.Rows
import DnsWork.Scans.Usable
import DnsWork.Tables.Held
import FictionetEngineDnsCounted.responder_resolve_Server_addresses_of_loop

/-! # The work of `addresses_of`

It goes over the records of the store once. Each address of the host is compared with the records of the reply, and may be copied into it. -/

open Aeneas Aeneas.Std Result Counted fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderLookupReturns
open DnsResponderLookupExact (StagedName)
open DnsResponderLookupReferral (AddrOf)
open DnsResponderFull (Seats)
open DnsEffect.Responder.Resolve (AddressesOf.At wantedB)

set_option autoImplicit false

namespace DnsWork

variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}

/-- Row `i` is an address of `host`. -/
def IsAddress (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (six : Bool) (cls : U16) (host : Dns.Name) (i : Nat) :
    Prop :=
  ∃ (inRows : i < (recordRows MI s).length) (x : Dns.RR), rrOf (octetsOf MI s) (recordRows MI s)[i] = some x ∧ AddrOf six cls host x

/-- What one address costs: it is compared with `places` records, and copied. -/
noncomputable def addressSteps (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (places i : Nat) : Nat :=
  1282 * places + dataOctets MI s i + 300

/-- The walk of `addresses_of` before row `i`, for the host at `target`. The records of the reply from `first` to `stop` were there before it. -/
structure Adds (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR) (part : responder.resolve.Part)
    (target first stop : Usize) (host : Dns.Name) (before : List Dns.RR) (start s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (i : Usize) : Prop where
  inv : Inv MI config held part s rp
  staged : StagedName MI s rp target host
  adding : ∀ L, Built MI s rp L → DnsResponderLookupAdditional.Adding MI s rp first stop before i.val L
  keeps : DnsResponderLookupFrame.Keeps MI 0 start s

variable {part : responder.resolve.Part} {target first stop i next : Usize} {host : Dns.Name} {before : List Dns.RR}
  {start s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}

theorem Adds.pass (adds : Adds MI config held part target first stop host before start s rp i) (step : next.val = i.val + 1) :
    Adds MI config held part target first stop host before start s rp next :=
  { adds with adding := fun L built => (adds.adding L built).pass step }

theorem Adds.add (hlaw : DnsResponderArena.MemoryLawful MI) (adds : Adds MI config held part target first stop host before start s rp i)
    (step : next.val = i.val + 1) (additional : 2 ≤ rank part) (inUse : i.val < s.records_len.val) (addr : AddrRow MI s part i) {d : Usize}
    (run : responder.resolve.Server.add MI s rp part i .Own = ok (.Ok d, s', rp')) :
    Adds MI config held part target first stop host before start s' rp' next := by
  obtain ⟨L, rows⟩ := adds.inv.rows
  have kept := add_inv MI hlaw adds.inv part le_rfl i .Own [] inUse nofun addr run
  obtain ⟨_, _, added⟩ := (add_built MI hlaw adds.inv.good rp L part i .Own [] inUse rows.built rows.isOpen nofun run).on_ok d rfl
  exact {
    inv := (kept.on_ok d rfl).1
    staged := adds.staged.moves MI hlaw kept.moves
    adding := fun L' built => DnsResponderLookupNegative.built_unique added.built built ▸
      (adds.adding L rows.built).add step additional rows.isOpen kept.moves added.rr
    keeps := adds.keeps.trans (kept.moves.keeps.mono (Nat.zero_le _)) }

/-- The records that `rrset_among` looks at have places in the reply. -/
theorem Adds.places (adds : Adds MI config held part target first stop host before start s rp i) {most : Nat} (seats : Seats MI start most) :
    rp.answers.val + (stop.val - first.val) ≤ most + 1 := by
  obtain ⟨L, rows⟩ := adds.inv.rows
  obtain ⟨_, _, at_⟩ := id rows.built
  obtain ⟨_, length, _, all, -⟩ := adds.adding L rows.built
  obtain ⟨_, view, size⟩ := seats.keeps adds.keeps
  obtain rfl := DnsEffect.Lib.ok_inj (at_.sections_ref.symm.trans view)
  have fit := at_.sections_fit
  have total := congrArg List.length all
  rw [List.length_append, List.length_append, at_.glue_len, at_.extra_len] at total
  omega

/-- A row that the walk takes is an address of the host. -/
theorem Adds.isAddress (hlaw : DnsResponderArena.MemoryLawful MI) (adds : Adds MI config held part target first stop host before start s rp i)
    (valid : host.Valid) {six : Bool} {cls : U16} {row : responder.RecordRow} (at_ : AddressesOf.At MI s target six cls i row true) :
    IsAddress MI start six cls host i.val := by
  obtain ⟨rows, octets, -⟩ := DnsResponderLookupExact.keeps_rows MI adds.keeps
  obtain ⟨inRows, x, -, rowOk⟩ := row_view MI hlaw (adds.inv.good.toW MI none) i at_.lt
  unfold IsAddress
  rw [← rows, ← octets]
  exact ⟨inRows, x, rowOk.rr, DnsResponderLookupReferral.addrOf_of_at MI hlaw adds.inv.good valid adds.staged at_ inRows rowOk.rr⟩

/-- What is left at row `i`: a look at each row, and more for each address of the host. -/
noncomputable def addsSteps (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (places : Nat) (six : Bool) (cls : U16)
    (host : Dns.Name) (i : Nat) : Nat :=
  (s.records_len.val - i) * 1304 + owed (IsAddress MI s six cls host) (addressSteps MI s places) s.records_len.val i

theorem addsSteps_keeps {k : Nat} (keeps : DnsResponderLookupFrame.Keeps MI k start s) : addsSteps MI s = addsSteps MI start := by
  obtain ⟨_, _, rfl, -⟩ := keeps
  rfl

theorem adds_pass {places : Nat} {six : Bool} {cls : U16} (lt : i < s.records_len) :
    addsSteps MI s places six cls host (i.val + 1) + 1304 ≤ addsSteps MI s places six cls host i.val := by
  have := owed_pass (taken := IsAddress MI s six cls host) (cost := addressSteps MI s places) (i := i.val) (n := s.records_len.val) lt
  unfold addsSteps
  scalar_tac

theorem adds_take {places : Nat} {six : Bool} {cls : U16} (lt : i < s.records_len) (isAddress : IsAddress MI s six cls host i.val) :
    addsSteps MI s places six cls host i.val = 1304 + addressSteps MI s places i.val + addsSteps MI s places six cls host (i.val + 1) := by
  unfold addsSteps
  rw [owed_take lt isAddress]
  scalar_tac

theorem addresses_of_loop_work (hlaw : DnsResponderArena.MemoryLawful MI) (additional : 2 ≤ rank part) (valid : host.Valid) (six : Bool)
    (cls : U16) {most : Nat} (seats : Seats MI start most) (adds : Adds MI config held part target first stop host before start s rp i) :
    Bounded (Counted.responder.resolve.Server.addresses_of_loop MI s rp target six cls part first stop i)
      (addsSteps MI start (most + 1) six cls host i.val) := by
  refine Bounded.walk (n := start.records_len) (found := (s, rp)) (turns := fun (now : responder.Server M Z R B O S X × responder.write.Reply) =>
      Counted.responder.resolve.Server.addresses_of_loop MI now.1 now.2 target six cls part first stop)
    (fun now => Adds MI config held part target first stop host before start now.1 now.2)
    (fun _ i => addsSteps MI start (most + 1) six cls host i.val) (fun ⟨s, rp⟩ i adds go => ?_) adds
  replace go lt s rp := go lt (s, rp)
  have count : s.records_len = start.records_len := (DnsResponderLookupExact.keeps_rows MI adds.keeps).2.2.1
  rw [Counted.responder.resolve.Server.addresses_of_loop]
  by_cases lt : i < s.records_len
  · have owned row c read o c' := (names_end hlaw adds.inv.good).owner i row c o c' lt read
    have named stage view := (NameHere.staged valid (adds.staged stage view)).ends
    have short := dataOctets_keeps adds.keeps ▸ row_octets hlaw adds.inv.good lt
    have places := adds.places seats
    have pass next (step : i + 1#usize = ok next) := adds.pass (uscalar_add_ok step)
    have less := adds_pass (MI := MI) (places := most + 1) (six := six) (cls := cls) (host := host) (count ▸ lt)
    have there next (step : i + 1#usize = ok next) :
        addsSteps MI start (most + 1) six cls host next.val = addsSteps MI start (most + 1) six cls host (i.val + 1) :=
      congrArg _ (uscalar_add_ok step)
    have added {row c r s' rp' c' d next} (read : (Counted.responder.store.Server.record MI s i).run = ok (row, c))
        (wanted : wantedB row six cls = true)
        (run : (Counted.responder.resolve.Server.add MI s rp part i .Own).run = ok ((r, s', rp'), c'))
        (more : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue d)) (step : i + 1#usize = ok next) :
        Adds MI config held part target first stop host before start s' rp' next :=
      adds.add hlaw (uscalar_add_ok step) additional lt
        (addrRow_of_test MI hlaw adds.inv.good part i lt ((Counted.responder.store.Server.record.erase ..).mpr ⟨_, read⟩) wanted)
        (goes_on more ▸ (Counted.responder.resolve.Server.add.erase ..).mpr ⟨_, run⟩)
    have take {row c o c₁ st same c₂} (read : (Counted.responder.store.Server.record MI s i).run = ok (row, c)) (wanted : wantedB row six cls = true)
        (octets : (Counted.responder.store.Server.octets MI s).run = ok (o, c₁))
        (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
        (owner : (Counted.zones.same_name o row.owner st target).run = ok (same, c₂)) (isTrue : same = true) :=
      adds_take (MI := MI) (places := most + 1) (count ▸ lt) (adds.isAddress hlaw valid
          (.wanted lt ((Counted.responder.store.Server.record.erase ..).mpr ⟨_, read⟩) wanted
        ((Counted.responder.store.Server.octets.erase ..).mpr ⟨_, octets⟩) view (isTrue ▸ (Counted.zones.same_name.erase ..).mpr ⟨_, owner⟩)))
    replace go := go (count ▸ lt)
    bound_walk
    bound_prep
    all_goals first
      | scalar_tac
      | (have cost := take (by assumption) (by assumption) (by assumption) (by assumption) (by assumption) (by assumption);
          unfold addressSteps at cost; scalar_tac)
  · rw [ite_eq_right lt]
    bound_done

/-- The zone that `best_zone` finds is in use. -/
theorem best_inUse (hlaw : DnsResponderArena.MemoryLawful MI) (good : StoreGood MI config s) {x : Slice U8} {a : Usize} {n : Dns.Name}
    (here : NameHere x a n) {cls : U16} {z : Usize} {c : Nat}
    (run : (Counted.responder.store.Server.best_zone MI s x a cls).run = ok (some z, c)) : z < s.zones_len := by
  obtain ⟨_, starts⟩ := here.starts
  have := ((best_zone_max MI hlaw (good.toW MI none) _ _ _ _ here.valid starts _ _
    ((Counted.responder.store.Server.best_zone.erase ..).mpr ⟨_, run⟩)).1 z rfl).lt
  rwa [zoneRows_length MI (good.toW MI none)] at this

/-- The host is looked for among the zones, and among the records for the cut above it, for a server of a cut and for its addresses. -/
theorem addresses_of_work (hlaw : DnsResponderArena.MemoryLawful MI) {phase : responder.resolve.Part} (inv : Inv MI config held phase s rp)
    (valid : host.Valid) (staged : StagedName MI s rp target host) (six : Bool) (cls : U16) (glue : Bool)
    (before : rank phase ≤ rank (addrPart glue)) {most : Nat} (seats : Seats MI s most) :
    Bounded (Counted.responder.resolve.Server.addresses_of MI s rp target six cls glue)
      (1927 * s.zones_len.val + 5262 * s.records_len.val + 20 + addsSteps MI s (most + 1) six cls host 0) := by
  have tables := names_end hlaw inv.good
  obtain ⟨stage, view⟩ := ref_ok hlaw.stage s.arenas.stage
  have here := NameHere.staged valid (staged stage view)
  have named := here.ends
  have inUse z c := best_inUse hlaw inv.good here (cls := cls) (z := z) (c := c)
  obtain ⟨L, rows⟩ := inv.rows
  have walk {first stop} (bounds : DnsEffect.Responder.Resolve.Additionals rp first stop) :=
    addresses_of_loop_work (part := addrPart glue) (i := 0#usize) hlaw (by unfold addrPart; split <;> simp [rank]) valid six cls seats {
      inv := inv.mono before
      staged
      adding := fun _ built => by
        obtain rfl := DnsResponderLookupNegative.built_unique rows.built built
        exact .begin built bounds
      keeps := .refl MI 0 s }
  rw [Counted.responder.resolve.Server.addresses_of]
  cases glue <;> cases opt : rp.opt <;> bound_walk_split
  all_goals first | contradiction | bound_prep
  all_goals first
    | scalar_tac
    | refine ⟨?_, by scalar_tac⟩; simp only [DnsEffect.Responder.Resolve.optRow, opt]; scalar_tac

end DnsWork
