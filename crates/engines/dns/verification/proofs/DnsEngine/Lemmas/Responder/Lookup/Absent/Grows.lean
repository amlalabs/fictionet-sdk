import DnsEngine.Lemmas.Responder.Lookup.Absent.Base
import DnsEngine.Effect.Responder.Resolve.AddOnce
import DnsEngine.Effect.Responder.Resolve.Node
import DnsEngine.Effect.Responder.Resolve.Dname
import DnsEngine.Effect.Responder.Resolve.OneName
import DnsEngine.Effect.Responder.Resolve.Outside

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderLookupFrame DnsResponderFinish DnsResponderLookupBuilt
open DnsResponderLookupNegative

namespace DnsResponderLookupAbsent
variable {M Z R B O S X : Type}

/-! ## The answer section only grows

Every step of the lookup keeps the RRs already in the answer section at its
front: `AG A0` is `AInv` for some answer section that starts with `A0`. -/

/-- `AInv` with an answer section that starts with `A0`. -/
def AG (MI : responder.Memory M Z R B O S X) (config : responder.Config) (held : List Dns.RR)
    (ph : responder.resolve.Part) (A0 : List Dns.RR) (s : responder.Server M Z R B O S X)
    (rp : responder.write.Reply) : Prop :=
  ∃ A, AInv MI config held ph A s rp ∧ A0 <+: A

theorem AG.mono {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {p q : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held p A0 s rp) (hpq : rank p ≤ rank q) :
    AG MI config held q A0 s rp := by
  obtain ⟨A, hA, hp⟩ := h; exact ⟨A, hA.mono hpq, hp⟩

theorem AG.head {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A0 s rp) (c : U16) (a b : Bool) :
    AG MI config held ph A0 s { rp with rcode := c, aa := a, blocked := b } := by
  obtain ⟨A, hA, hp⟩ := h; exact ⟨A, hA.head c a b, hp⟩

theorem AG.of_ainv {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AInv MI config held ph A s rp) : AG MI config held ph A s rp :=
  ⟨A, h, List.prefix_refl _⟩

theorem AG.trans {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 A : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (h : AG MI config held ph A s rp) (hp : A0 <+: A) :
    AG MI config held ph A0 s rp := by
  obtain ⟨A', hA, hp'⟩ := h; exact ⟨A', hA, hp.trans hp'⟩

theorem ag_negative (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    (hph : rank ph ≤ rank .Authority) (z : Usize) (hz : z.val < s.zones_len.val) (rcode : U16)
    {r : core.result.Result Unit responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s rp z rcode = ok (r, s', rp')) :
    r = .Ok () → AG MI config held .Authority A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  intro hr
  exact ⟨A, ((negative_ainv MI hlaw hA hph z hz rcode h).2 hr).1, hp⟩

theorem ag_additional (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    {r s' rp'} (h : responder.resolve.Server.additional MI s rp = ok (r, s', rp')) :
    r = .Ok () → AG MI config held .Extra A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  intro hr
  exact ⟨A, (additional_ainv MI hlaw hA h).2 hr, hp⟩

theorem ag_add (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (i : Usize) (hi : i.val < s.records_len.val)
    {r : core.result.Result Usize responder.resolve.Full} {s' : responder.Server M Z R B O S X}
    {rp' : responder.write.Reply}
    (h : responder.resolve.Server.add MI s rp .Answer i .Own = ok (r, s', rp')) :
    Moves MI rp.staged.val s rp s' rp' ∧ SameHead rp rp' ∧ ∀ d, r = .Ok d → AG MI config held .Answer A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI
  obtain ⟨hm, hs, hd⟩ := DnsResponderLookupExact.add_answer_ainv MI hlaw hA i hi h
  refine ⟨hm, hs, fun d hdd => ?_⟩
  obtain ⟨_, y, _, _hr11⟩ := hd d hdd; obtain ⟨hA', -⟩ := _hr11
  exact ⟨A ++ [y], hA', hp.trans (List.prefix_append _ _)⟩

/-- A run that ends with `doneOr r` completes the answer when `r` does, and
never goes on to another name. -/
theorem doneOr_out {Q : Prop} {r : core.result.Result Unit responder.resolve.Full} (hq : r = .Ok () → Q) :
    (DnsEffect.Responder.Resolve.doneOr r = .Ok .Done → Q) ∧
      (∀ a l, DnsEffect.Responder.Resolve.doneOr r ≠ .Ok (.Next a l)) := by
  cases r with
  | Ok u => cases u; exact ⟨fun _ => hq rfl, fun _ _ h => by cases h⟩
  | Err e => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩

/-- `add_once` keeps the answer section at the front. -/
theorem ag_add_once (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (d : Usize) (hd : d.val < s.records_len.val) {r s' rp'}
    (h : responder.resolve.Server.add_once MI s rp d = ok (r, s', rp')) :
    SameHead rp rp' ∧ (r = .Ok () → AG MI config held .Answer A0 s' rp') := by
  rcases (DnsEffect.Responder.Resolve.add_once_effect MI s rp d r s' rp').mp h with ⟨-, w⟩
  clear h
  generalize (0#usize) = n at w
  induction w with
  | present _ _ _ => exact ⟨SameHead.refl rp, fun _ => hI⟩
  | next _ _ _ _ _ ih => exact ih
  | added _ add =>
    obtain ⟨-, hs, hadd⟩ := ag_add MI hlaw hI d hd add
    exact ⟨hs, fun _ => hadd _ rfl⟩
  | full _ add =>
    obtain ⟨-, hs, -⟩ := ag_add MI hlaw hI d hd add
    exact ⟨hs, fun h => by cases h⟩

/-- The walk of `node` over the zone rows keeps the answer section at the
front, and never goes on to another name. -/
theorem node_walk_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} (A0 : List Dns.RR) (z at_ : Usize) (qtype : U16)
    (fresh : Bool) :
    ∀ (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (added : I32) (i : Usize) r s' rp',
      AG MI config held .Answer A0 s rp → z.val < s.zones_len.val →
      DnsEffect.Responder.Resolve.Node.Walk MI z at_ qtype fresh s rp added i r s' rp' →
      (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧ (∀ a l, r ≠ .Ok (.Next a l)) := by
  intro s rp added i r s' rp' hI hz w
  induction w with
  | pass _ _ _ ih => exact ih hI hz
  | @put s s1 s' rp rp1 rp' added added1 i i1 row res cell put _ _ _ ih =>
    have hi : i.val < s.records_len.val := by
      cases cell with
      | taken lt _ _ _ _ _ _ => exact lt
    cases put with
    | add _ add =>
      obtain ⟨hm1, -, hadd⟩ := ag_add MI hlaw hI i hi add
      have hzl : s1.zones_len = s.zones_len := DnsResponderLookupBuilt.Keeps.zones_len hm1.keeps
      exact ih (hadd _ rfl) (by rw [hzl]; exact hz)
    | once _ once =>
      obtain ⟨-, hadd⟩ := ag_add_once MI hlaw hI i hi once
      have hmv := add_once_moves MI hlaw 0 _ s rp i (Nat.zero_le _) (stageLen_of MI hlaw s).choose_spec once
      have hzl : s1.zones_len = s.zones_len := DnsResponderLookupBuilt.Keeps.zones_len hmv.keeps
      exact ih (hadd rfl) (by rw [hzl]; exact hz)
  | full _ _ => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
  | nodata _ neg =>
    exact doneOr_out fun hr => (ag_negative MI hlaw hI (by simp [rank]) z hz _ neg hr).mono (by simp [rank])
  | answered _ _ addl => exact doneOr_out (ag_additional MI hlaw hI addl)

/-- `node` keeps the answer section at the front: NODATA, the RRs the QTYPE
selects, or the CNAME and its target. -/
theorem node_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (z at_ len : Usize) (hz : z.val < s.zones_len.val) (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.node MI s rp z at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → SameHead rp rp' ∧ AG MI config held .Answer A0 s' rp') := by
  have hg : DnsResponderStore.StoreGood MI config s := by obtain ⟨A, hA, -⟩ := hI; exact hA.good
  match (DnsEffect.Responder.Resolve.node_effect MI s rp z at_ len r s' rp').mp h with
  | .cname (view := hst) (first := ho) (add := h1) .. =>
    obtain ⟨m, hmv, -, hmat⟩ := hn
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat _ hst)
    obtain ⟨hil, y, hfas⟩ := first_at_some MI hlaw hg z _ at_ _ m rest hmv hrest _ ho
    obtain ⟨-, hs1, hadd⟩ := ag_add MI hlaw hI _ hfas.in_records h1
    exact ⟨fun h => (by cases h), fun a l _ => ⟨hs1, hadd _ rfl⟩⟩
  | .cnameFull .. | .unheld .. => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
  | .noCname (walk := w) .. | .data (walk := w) .. =>
    obtain ⟨h1, h2⟩ := node_walk_ag MI hlaw A0 z at_ _ _ s rp 0#i32 0#usize _ _ _ hI hz w
    exact ⟨h1, fun a l hal => absurd hal (h2 a l)⟩

theorem ag_staged {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} (hI : AG MI config held ph A0 s rp)
    {o : Option Usize}
    (hshape : ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }))
    (hm : Moves MI rp.staged.val s rp s' rp')
    (hle : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp'.staged.val ≤ st.length) :
    AG MI config held ph A0 s' rp' := by
  obtain ⟨A, hA, hp⟩ := hI; exact ⟨A, ainv_staged hA hshape hm hle, hp⟩

theorem stage_octets_shape (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    (s : responder.Server M Z R B O S X) (rp : responder.write.Reply) (fr len : Usize)
    {o : Option Usize} {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hstg : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      rp.staged.val ≤ st.length)
    (h : responder.write.Server.stage_octets MI s rp fr len = ok (o, s', rp')) :
    ∃ t, s' = { s with arenas := { s.arenas with stage := t } } ∧
      ((o = none ∧ rp' = rp) ∨ ∃ i : Usize, o = some rp.staged ∧ rp' = { rp with staged := i }) := by
  obtain ⟨st, _, hLw10⟩ := hlaw.stage s.arenas.stage; have hst := hLw10.as_ref
  obtain ⟨oc, hoc, -⟩ := DnsResponderStore.octets_ok MI hlaw s
  obtain ⟨t, st', hs, _hr5⟩ := stage_octets_prefix MI hlaw s rp fr len st hst (hstg st hst) oc hoc h
  obtain ⟨-, -, hc⟩ := _hr5
  refine ⟨t, hs, ?_⟩
  rcases hc with ⟨ho, hrp, -⟩ | ⟨ho, -, -, hi⟩
  · exact Or.inl ⟨ho, hrp⟩
  · obtain ⟨i, -, hrp, -⟩ := hi
    exact Or.inr ⟨i, ho, hrp⟩

theorem ag_staged_le {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {ph : responder.resolve.Part} {A0 : List Dns.RR} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} (hI : AG MI config held ph A0 s rp) :
    ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st → rp.staged.val ≤ st.length := by
  intro st hst
  obtain ⟨A, hIA, -⟩ := hI
  obtain ⟨L, hR407⟩ := hIA.rows; obtain ⟨st0, rows, hba⟩ := hR407.built
  have hst' := hba.stage_ref; have hstg := hba.staged_le
  rw [hst, ok.injEq] at hst'; subst hst'; exact hstg

/-- `push` writes its row after the answer section's rows: the RRs of the
answer section stay at the front. -/
theorem push_prefix (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} (hb : Built MI s rp L)
    (part : responder.resolve.Part) (rec : fictionet_proto_dns.dns_message.Record)
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : responder.resolve.Server.push MI s rp part rec = ok (.Ok (), s', rp')) {L' : Secs}
    (hb' : Built MI s' rp' L') : L.an <+: L'.an ∧ SameHead rp rp' := by
  obtain ⟨st, rows, hba⟩ := hb
  have hst := hba.stage_ref; have hrows := hba.sections_ref; have hstg := hba.staged_le; have hA := hba.answers_len
  have hcnt := hba.sections_fit; have fA := hba.answers_flat
  match push_spec MI hlaw s rp part rec rows hrows h with
  | .pushed (i := i) (n := n) (count := hi) (at_ := hn) (view := hrows') .. =>
  obtain ⟨st', rows'', hba⟩ := hb'
  have hst' := hba.stage_ref; have hrows'' := hba.sections_ref; have hA' := hba.answers_len; have fA' := hba.answers_flat
  have e1 : st' = st := by
    have : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st' := hst'
    rw [hst, ok.injEq] at this; exact this.symm
  subst e1
  rw [hrows', ok.injEq] at hrows''; subst hrows''
  have hbs : (bump part rp i).staged = rp.staged ∧ rp.answers.val ≤ (bump part rp i).answers.val ∧
      SameHead rp (bump part rp i) ∧ rp.answers.val ≤ posOf part rp := by
    cases part <;> refine ⟨rfl, ?_, ⟨rfl, rfl, rfl⟩, ?_⟩ <;> simp only [bump, posOf, countOf] at hi ⊢ <;> omega
  obtain ⟨hst_eq, hans, hsh, hposle⟩ := hbs
  rw [hst_eq] at fA'
  have hsv : (rows.set n rec).val = rows.val.set n.val rec := Slice.set_val_eq rows n rec
  have ht : List.take rp.answers.val ((rows.set n rec).val.slice 0 (bump part rp i).answers.val) =
      rows.val.slice 0 rp.answers.val := by
    simp only [List.slice_zero_j, List.take_take, Nat.min_eq_left hans]
    rw [hsv, List.take_set_of_le (by omega)]
  have f1 := List.forall₂_take rp.answers.val fA'
  rw [ht] at f1
  have hu : ∀ a b b', RowFlat (st'.val.take rp.staged.val) a b → RowFlat (st'.val.take rp.staged.val) a b' →
      b = b' := fun _ _ _ => rowFlat_unique
  have e2 := forall₂_unique hu fA f1
  refine ⟨?_, hsh⟩
  rw [e2]; exact List.take_prefix _ _

/-- `dname` keeps the answer section at the front: the DNAME, then the
CNAME made from it (RFC 6672 3.1), or YXDOMAIN. -/
theorem dname_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (d at_ len : Usize) (hd : d.val < s.records_len.val)
    (hdk : ∀ hj : d.val < (recordRows MI s).length, ((recordRows MI s)[d.val]'hj).kind = responder.store.DNAME)
    (hn : NameIn MI s rp at_ len) {r s' rp'}
    (h : responder.resolve.Server.dname MI s rp d at_ len = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → SameHead rp rp' ∧ AG MI config held .Answer A0 s' rp') := by
  have hInv : Inv MI config held .Answer s rp := by obtain ⟨A, hA, -⟩ := hI; exact hA.toInv
  have hstep := dname_inv MI hlaw hInv d at_ len hd hdk hn h
  cases (DnsEffect.Responder.Resolve.dname_effect MI s rp d at_ len r s' rp').mp h with
  | onceFull _ => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
  | long once _ _ _ =>
    obtain ⟨-, hadd1⟩ := ag_add_once MI hlaw hI d hd once
    exact ⟨fun _ => ((hadd1 rfl).head _ _ _).mono (by simp [rank]), fun _ _ h => by cases h⟩
  | @short s1 s' rp1 rp' row pre t res once _ _ _ tail =>
    obtain ⟨hs1, hadd1⟩ := ag_add_once MI hlaw hI d hd once
    have I1 := hadd1 rfl
    cases tail with
    | againFull _ => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
    | dataFull _ _ => exact ⟨fun h => (by cases h), fun _ _ h => by cases h⟩
    | @pushed nm a3 e de s2 s3 s4 rp2 rp3 rp4 rec r h2 h3 _ _ _ h4 =>
      obtain ⟨Ls1, hLs1⟩ := stageLen_of MI hlaw s1
      obtain ⟨hm2, ho2, -⟩ := stage_again_moves MI hlaw s1 rp1 _ _ rp1.staged.val le_rfl Ls1 hLs1 h2
      have hsh2 := stage_again_shape MI hlaw s1 rp1 _ _ h2
      have I2 := ag_staged I1 hsh2 hm2 (fun st hst => by
        obtain ⟨-, h2v, h2l⟩ := ho2 nm rfl; rw [hLs1 st hst]; omega)
      have hh2 : SameHead rp1 rp2 := by
        obtain ⟨t, -, hc⟩ := hsh2; rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
      obtain ⟨Ls2, hLs2⟩ := stageLen_of MI hlaw s2
      obtain ⟨hm3, ho3, -⟩ := stage_octets_moves MI hlaw s2 rp2 _ _ rp2.staged.val le_rfl Ls2 hLs2 h3
      have hsh3 := stage_octets_shape MI hlaw s2 rp2 _ _ (ag_staged_le I2) h3
      have I3 := ag_staged I2 hsh3 hm3 (fun st hst => by
        obtain ⟨-, h3v, h3l⟩ := ho3 a3 rfl; rw [hLs2 st hst]; omega)
      have hh3 : SameHead rp2 rp3 := by
        obtain ⟨t, -, hc⟩ := hsh3; rcases hc with ⟨-, rfl⟩ | ⟨i, -, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
      have hr : ∀ x, DnsEffect.Responder.Resolve.dnameStep r rp'.qtype nm t = .Ok x → r = .Ok () := by
        intro x hx
        cases r with
        | Ok u => cases u; rfl
        | Err e => cases hx
      obtain ⟨A3, hA3, hp3⟩ := I3
      obtain ⟨L3, hR6⟩ := hA3.rows; have hb3 := hR6.built; have ha3 := hR6.an
      rw [← ha3] at hp3
      refine ⟨fun hdn => ?_, fun a l hal => ?_⟩
      · rw [hr _ hdn] at h4
        have hAI4 := hstep.1 hdn; have g4 := hAI4.good; have d4 := hAI4.data
        obtain ⟨L4, hR310⟩ := hAI4.rows; have hb4 := hR310.built; have hf4 := hR310.allFrom; have ho4 := hR310.isOpen
        obtain ⟨hpre, _⟩ := push_prefix MI hlaw hb3 _ _ h4 hb4
        exact ⟨L4.an, {
          good := g4,
          data := d4,
          rows := ⟨L4, { built := hb4, allFrom := hf4, isOpen := ho4, an := rfl }⟩ }, hp3.trans hpre⟩
      · rw [hr _ hal] at h4
        obtain ⟨hI4, -⟩ := hstep.2 a l hal
        have g4 := hI4.good; have d4 := hI4.data
        obtain ⟨L4, hR311⟩ := hI4.rows; have hb4 := hR311.built; have hf4 := hR311.allFrom; have ho4 := hR311.isOpen
        obtain ⟨hpre, hh4⟩ := push_prefix MI hlaw hb3 _ _ h4 hb4
        refine ⟨hs1.trans (hh2.trans (hh3.trans hh4)), L4.an, {
          good := g4,
          data := d4,
          rows := ⟨L4, { built := hb4, allFrom := hf4, isOpen := ho4, an := rfl }⟩ }, ?_⟩
        exact hp3.trans hpre

theorem wildOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {z : Usize} {qtype wanted : U16} {cname : Bool} {src m : Dns.Name} {A0 A : List Dns.RR} {aa0 : Bool}
    {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : WildOut MI config held z qtype wanted cname src m A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) := by
  obtain ⟨hd, hn⟩ := h
  refine ⟨fun hr => ?_, fun a l hr => ?_⟩
  · obtain ⟨L', w⟩ := hd hr
    obtain ⟨L, hR312⟩ := w.inv.rows; have hb := hR312.built; have hf := hR312.allFrom; have ho := hR312.isOpen
    have e := built_unique hb w.built
    subst e
    obtain ⟨N, hN, -⟩ := w.wildAn
    exact ⟨L.an, { good := w.inv.good, data := w.inv.data, rows := ⟨L, { built := hb, allFrom := hf, isOpen := ho, an := rfl }⟩ },
      by rw [hN]; exact hp.trans (List.prefix_append _ _)⟩
  · obtain ⟨t, L', w⟩ := hn a l hr
    obtain ⟨L, hR313⟩ := w.inv.rows; have hb := hR313.built; have hf := hR313.allFrom; have ho := hR313.isOpen
    have e := built_unique hb w.built
    subst e
    obtain ⟨N, hN, -⟩ := w.wildAn
    exact ⟨⟨L.an, { good := w.inv.good, data := w.inv.data, rows := ⟨L, { built := hb, allFrom := hf, isOpen := ho, an := rfl }⟩ },
      by rw [hN]; exact hp.trans (List.prefix_append _ _)⟩, w.rcode, w.aa⟩

theorem nxOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {A0 A : List Dns.RR} {aa0 : Bool} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : NxOut MI config held A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) :=
  ⟨fun hr => ((AG.of_ainv (h.1 hr).1).trans hp).mono (by simp [rank]), fun a l hr => absurd hr (h.2 a l)⟩

theorem absentOut_ag {MI : responder.Memory M Z R B O S X} {config : responder.Config} {held : List Dns.RR}
    {s : responder.Server M Z R B O S X} {z : Usize} {qtype : U16} {any : responder.write.AnyAnswer}
    {m : Dns.Name} {A0 A : List Dns.RR}
    {aa0 : Bool} {r : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (h : AbsentOut MI config held s z qtype any m A aa0 r s' rp') (hp : A0 <+: A) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = aa0) := by
  rcases h with ⟨k, -, hw, hn⟩ | ⟨-, hn⟩
  · by_cases ho : Occupied MI s z (Dns.wildcardLabel :: m.drop k)
    · obtain ⟨_, _, -, -, hwo⟩ := hw ho
      exact wildOut_ag hwo hp
    · exact nxOut_ag (hn ho) hp
  · exact nxOut_ag hn hp

theorem aaOf_eq (first : Bool) (rp : responder.write.Reply) :
    DnsEffect.Responder.Resolve.aaOf first rp = (first || rp.aa) := by
  cases first <;> rfl

/-- One `one_name` call keeps the answer section at the front; going on to
another name, it keeps NOERROR, sets AA for the question's name, and stages
the next name. -/
theorem one_name_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR}
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} (hI : AG MI config held .Answer A0 s rp)
    (at_ len : Usize) (hn : NameIn MI s rp at_ len) (hrc : rp.rcode = responder.write.NOERROR) (first : Bool)
    (ask : responder.Ask) {r s' rp'}
    (h : responder.resolve.Server.one_name MI s rp at_ len first ask = ok (r, s', rp')) :
    (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
    (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
      rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa) ∧ NameIn MI s' rp' a l) := by
  have hInv : Inv MI config held .Answer s rp := by obtain ⟨A, hA, -⟩ := hI; exact hA.toInv
  have hstep := one_name_inv MI hlaw hInv at_ len hn first ask h
  have hg := hInv.good
  suffices H : (r = .Ok .Done → AG MI config held .Extra A0 s' rp') ∧
      (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) from
    ⟨H.1, fun a l hr => ⟨(H.2 a l hr).1, (H.2 a l hr).2.1, (H.2 a l hr).2.2, (hstep.next a l hr).2⟩⟩
  have hdone : ∀ {r : core.result.Result responder.resolve.Step responder.resolve.Full}
      {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {X : Prop},
      (∀ a l, r ≠ .Ok (.Next a l)) → (r = .Ok .Done → X) →
      (r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) :=
    fun hno hx => ⟨hx, fun a l hr => absurd hr (hno a l)⟩
  have hb1 : ∀ (b1 : Bool), AG MI config held .Answer A0 s { rp with aa := b1 } := fun b1 =>
    hI.head rp.rcode b1 rp.blocked
  have hnext : ∀ {b1 : Bool}, b1 = (first || rp.aa) →
      ∀ {r : core.result.Result responder.resolve.Step responder.resolve.Full}
        {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply} {X : Prop},
      ((r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → SameHead { rp with aa := b1 } rp' ∧
        AG MI config held .Answer A0 s' rp')) →
      (r = .Ok .Done → X) ∧ (∀ a l, r = .Ok (.Next a l) → AG MI config held .Answer A0 s' rp' ∧
        rp'.rcode = responder.write.NOERROR ∧ rp'.aa = (first || rp.aa)) := by
    intro b1 hb r s' rp' X ⟨h1, h2⟩
    refine ⟨h1, fun a l hr => ?_⟩
    obtain ⟨⟨e1, e2, -⟩, hag⟩ := h2 a l hr
    exact ⟨hag, by rw [e1]; exact hrc, by rw [e2, hb]⟩
  -- the zone the name is answered from, and the stage it is read from
  have hzoned : ∀ {st z o}, DnsEffect.Responder.Resolve.OneName.Zoned MI s rp at_ first st z o →
      z.val < s.zones_len.val ∧ MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st := by
    intro st z o hz
    cases hz with
    | mk look ds _ =>
      cases look with
      | mk _ _ view best =>
        exact ⟨ds_zone_lt MI _ (best_zone_lt MI hlaw hg _ at_ _ _ best) _ _ _ ds, view⟩
  have e1 := aaOf_eq first rp
  have hn' := hn
  obtain ⟨m, hmv, hml, hmat⟩ := hn'
  cases (DnsEffect.Responder.Resolve.one_name_effect MI s rp at_ len first ask r s' rp').mp h with
  | loop _ _ =>
    exact hdone (fun _ _ h => by cases h)
      (fun _ => (hI.head responder.write.SERVFAIL rp.aa rp.blocked).mono (by simp [rank]))
  | outsideFirst _ _ hout =>
    obtain ⟨rfl, hrun⟩ := (DnsEffect.Responder.Resolve.outside_effect MI _ _ _ _ at_).mp hout
    cases hrun with
    | blocked _ _ =>
      exact hdone (fun _ _ h => by cases h) (fun _ => (hI.head _ rp.aa true).mono (by simp [rank]))
    | refused _ _ =>
      exact hdone (fun _ _ h => by cases h) (fun _ => (hI.head _ rp.aa rp.blocked).mono (by simp [rank]))
  | outsideLater _ _ => exact hdone (fun _ _ h => by cases h) (fun _ => hI.mono (by simp [rank]))
  | node zoned _ hnode =>
    exact hnext e1 (node_ag MI hlaw (hb1 _) _ at_ len (hzoned zoned).1 (hn.head rp.rcode _ rp.blocked) hnode)
  | dsAtCut zoned _ _ hnode =>
    exact hnext e1 (node_ag MI hlaw (hb1 _) _ at_ len (hzoned zoned).1 (hn.head rp.rcode _ rp.blocked) hnode)
  | nodata zoned _ _ neg =>
    have hq := doneOr_out (Q := AG MI config held .Extra A0 _ _) fun hr =>
      (ag_negative MI hlaw (hb1 _) (by simp [rank]) _ (hzoned zoned).1 _ neg hr).mono (by simp [rank])
    exact hdone hq.2 hq.1
  | absent zoned _ _ _ habs =>
    obtain ⟨A, hA, hp⟩ := hb1 (DnsEffect.Responder.Resolve.aaOf first rp)
    have hrc' : ({ rp with aa := DnsEffect.Responder.Resolve.aaOf first rp } : responder.write.Reply).rcode =
        responder.write.NOERROR := hrc
    have hout := absent_spec MI hlaw hA hrc' _ (hzoned zoned).1 at_ len m ⟨hmv, hml, hmat⟩ ask habs
    obtain ⟨h1, h2⟩ := absentOut_ag hout hp
    refine ⟨h1, fun a l hr => ?_⟩
    obtain ⟨g, rc, ha⟩ := h2 a l hr
    exact ⟨g, rc, by rw [ha, e1]⟩
  | dname zoned _ _ ho1 hdn =>
    obtain ⟨hzl, hst⟩ := hzoned zoned
    obtain ⟨rest, hrest⟩ := drop_of_at (hmat _ hst)
    obtain ⟨hj, y, hdas⟩ := dname_above_some MI hlaw hg _ _ at_ m rest hmv hrest _ ho1
    exact hnext e1 (dname_ag MI hlaw (hb1 _) _ at_ len hdas.in_records (fun hj' => hdas.kind_dname)
      (hn.head rp.rcode _ rp.blocked) hdn)
  | triedCut => exact hdone nofun nofun
  | referral _ _ _ _ href =>
    obtain ⟨A, hA, hp⟩ := hI
    obtain ⟨-, -, -, hn1⟩ := referral_ainv MI hlaw hA (by simp [rank]) _ _ href
    have hq := doneOr_out (Q := AG MI config held .Extra A0 _ _) fun hr => ⟨A, hn1 hr, hp⟩
    exact hdone hq.2 hq.1

/-- Across a completed walk the answer section only grows. -/
theorem follows_ag (MI : responder.Memory M Z R B O S X) (hlaw : DnsResponderArena.MemoryLawful MI)
    {config : responder.Config} {held : List Dns.RR} {A0 : List Dns.RR} (ask : responder.Ask)
    {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {at_ len : Usize} {first : Bool}
    {s' : responder.Server M Z R B O S X} {rp' : responder.write.Reply}
    (hf : Follows MI ask s rp at_ len first s' rp') :
    AG MI config held .Answer A0 s rp → NameIn MI s rp at_ len → rp.rcode = responder.write.NOERROR →
      AG MI config held .Extra A0 s' rp' := by
  induction hf with
  | done h => exact fun hI hn hrc => (one_name_ag MI hlaw hI _ _ hn hrc _ ask h).1 rfl
  | next h _ ih =>
    intro hI hn hrc
    obtain ⟨g, rc, -, hn'⟩ := (one_name_ag MI hlaw hI _ _ hn hrc _ ask h).2 _ _ rfl
    exact ih g hn' rc


end DnsResponderLookupAbsent
