import IpLayer.Lemmas.Expire

/-! # `Ip::expire_key`: the expired reassemblies an arriving fragment ends

`Ip::expire_key` runs before a fragment is taken. When the fragment's key has a reassembly, that one ends if
its deadline has come. When it has none, every reassembly whose deadline has come ends, as at a pull
(`Ip::expire`), so none is given up without the Time Exceeded it owes (RFC 792, RFC 8200 section 4.5).
An ending logs a silent `expireReasm4` or `expireReasm6` after any drops that make room. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What an arrival logs ahead of its own event: the silent events `pre`, at the time `t`, of the
reassemblies `Ip::expire_key` ended because their deadlines had come. -/
structure ArrivalPre
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  ids : IpLayerId4.IdsRun (hostOf c e4 e6 g4 g6) c q (IpLayerId4.hostIds s.host) pre q0 (IpLayerId4.hostIds s1.host)
  /-- Every event frees one reassembly or makes room for a report. -/
  expiries : ∀ e ∈ pre, ExpiryAt e t
  /-- With nothing logged, nothing changes. -/
  none_expired : pre = [] → s1 = s
  /-- When anything expired, the clock is at `t`. -/
  now_eq : pre ≠ [] → s1.host.now.val = t
  /-- The reassemblies left are some of those there were. -/
  reasm_sub : ∀ e ∈ q0.reasm, e ∈ q.reasm
  limit_kept : LimitKept pre s s1 q q0

/-- The run of the events. -/
theorem ArrivalPre.runs {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat} {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {q q0 : Whole.State} {pre : List Whole.Ev} (before : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre) :
    Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) pre q0 :=
  before.ids.runs

/-- An arrival that ends no reassembly logs nothing ahead of its own event. -/
theorem ArrivalPre.refl
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128) (t : Nat)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) :
    ArrivalPre mem c e4 e6 g4 g6 t s s q q [] :=
  { ids := .nil, expiries := fun _ h => (nomatch h), none_expired := fun _ => rfl,
    now_eq := fun h => absurd rfl h, reasm_sub := fun _ h => h, limit_kept := fun _ => ⟨rfl, rfl⟩ }

/-- The events take nothing from another layer, give it nothing, and happen at `t`. -/
theorem ArrivalPre.io
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {t : Nat}
    {s s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q0 : Whole.State} {pre : List Whole.Ev}
    (h : ArrivalPre mem c e4 e6 g4 g6 t s s1 q q0 pre) : ∀ e ∈ pre, QuietAt c e4 e6 g4 g6 e t :=
  fun e he => (h.expiries e he).quiet c e4 e6 g4 g6

/-- What the end of the reassembly of `k` does to the reassemblies: there was one, past its deadline and not
complete, and those of every other key stay. -/
theorem ExpiryOf.step {cfg : HostConfig} {ch : Choices} {e : Whole.Ev} {t : Nat} {k : Key} {q q' : Whole.State}
    (h : ExpiryOf e t k) (hs : Whole.Step cfg ch q e q') :
    (∃ r, (k, r) ∈ q.reasm ∧ r.deadline ≤ t ∧ ¬ ∃ n z, Finished r n z) ∧
      q'.reasm = q.reasm.filter (fun p => decide (p.1 ≠ k)) := by
  rcases h with ⟨owe, rfl⟩ | ⟨owe, rfl⟩ <;>
    obtain ⟨r, hm, _, hd, hf, _, rfl⟩ := hs <;> exact ⟨⟨r, hm, hd, hf⟩, rfl⟩

/-- An event ends the reassembly of one key. -/
theorem ExpiryOf.key_unique {e : Whole.Ev} {t : Nat} {k k' : Key} (h : ExpiryOf e t k) (h' : ExpiryOf e t k') :
    k = k' := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases h' with ⟨_, same⟩ | ⟨_, same⟩ <;> cases same <;> rfl

/-- Expiry does not change how many reassemblies the host has room for. -/
theorem expiries_slots {cfg : HostConfig} {ch : Choices} {t : Nat} {q q0 : Whole.State} {pre : List Whole.Ev}
    (runs : Machines.Rfc.Runs (· = q) (Whole.Step cfg ch) pre q0) (expiries : ∀ e ∈ pre, ExpiryAt e t) :
    q0.slots = q.slots := by
  induction runs with
  | nil start => rw [start]
  | snoc _ step ih =>
    rw [← ih fun e inside => expiries e (List.mem_append_left _ inside)]
    rcases expiries _ (List.mem_append_right _ List.mem_cons_self) with ⟨k, ⟨owe, rfl⟩ | ⟨owe, rfl⟩⟩ | ⟨f, rfl⟩
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
    · obtain ⟨_, _, _, _, rfl⟩ := step; rfl

/-- A run of ends of reassemblies at `t` from `q` to `q0`: `q0` holds some of the reassemblies of `q`, each
one that is gone has its own event, and each event is of one that was there, past its deadline and not
complete, and is gone. -/
theorem expiries_reasm {cfg : HostConfig} {ch : Choices} {t : Nat} {q q0 : Whole.State} {pre : List Whole.Ev}
    (hr : Machines.Rfc.Runs (· = q) (Whole.Step cfg ch) pre q0) (hx : ∀ e ∈ pre, ExpiryAt e t) :
    (∀ kr ∈ q0.reasm, kr ∈ q.reasm) ∧
    (∀ kr ∈ q.reasm, kr ∈ q0.reasm ∨ ∃ e ∈ pre, ExpiryOf e t kr.1) ∧
    (∀ e ∈ pre, ∀ k, ExpiryOf e t k →
      (∃ r, (k, r) ∈ q.reasm ∧ r.deadline ≤ t ∧ ¬ ∃ n z, Finished r n z) ∧ ∀ r, (k, r) ∉ q0.reasm) := by
  induction hr with
  | nil h => subst h; exact ⟨fun _ h => h, fun _ h => Or.inl h, fun _ h => nomatch h⟩
  | @snoc log q1 q2 ev _ hs ih =>
    obtain ⟨sub1, gone1, due1⟩ := ih fun e he => hx e (List.mem_append_left _ he)
    rcases hx ev (List.mem_append_right _ (List.mem_singleton.mpr rfl)) with ⟨k, hk⟩ | ⟨f, rfl⟩
    swap
    · obtain ⟨rest, head, ipv6, large, rfl⟩ := hs
      refine ⟨sub1, fun kr member => ?_, fun e member k ended => ?_⟩
      · exact (gone1 kr member).imp id fun ⟨e, inside, ended⟩ => ⟨e, List.mem_append_left _ inside, ended⟩
      · rcases List.mem_append.mp member with earlier | last
        · exact due1 e earlier k ended
        · have same := List.mem_singleton.mp last
          rw [same] at ended
          rcases ended with ⟨_, impossible⟩ | ⟨_, impossible⟩ <;> cases impossible
    obtain ⟨⟨r, hm, hd, hf⟩, hq⟩ := hk.step hs
    refine ⟨fun kr h => ?_, fun kr h => ?_, fun e he k' hk' => ?_⟩
    · rw [hq] at h
      exact sub1 kr (List.mem_filter.mp h).1
    · rcases gone1 kr h with h1 | ⟨e, he, hke⟩
      · by_cases hkk : kr.1 = k
        · exact Or.inr ⟨ev, List.mem_append_right _ (List.mem_singleton.mpr rfl), hkk ▸ hk⟩
        · exact Or.inl (by rw [hq]; exact List.mem_filter.mpr ⟨h1, by simpa using hkk⟩)
      · exact Or.inr ⟨e, List.mem_append_left _ he, hke⟩
    · rcases List.mem_append.mp he with he | he
      · obtain ⟨h1, h2⟩ := due1 e he k' hk'
        exact ⟨h1, fun r' h => h2 r' (by rw [hq] at h; exact (List.mem_filter.mp h).1)⟩
      · rw [List.mem_singleton.mp he] at hk'
        obtain ⟨⟨r', hm', hd', hf'⟩, hq'⟩ := hk'.step hs
        exact ⟨⟨r', sub1 _ hm', hd', hf'⟩, fun r'' h => by
          rw [hq'] at h
          simpa using (List.mem_filter.mp h).2⟩

/-- The branch `Ip::expire_key` takes, by the slot `idx` its search gives. Every proof about it reads this. -/
theorem expire_key_run
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (eff : U64) (idx : Usize) (hfind : reasm.Reassembly.find mem s.reasm key = ok idx) :
    Ip.expire_key mem s key eff =
      if idx = s.reasm.count then Ip.expire mem s eff
      else (do
        let b ← reasm.Reassembly.expired mem s.reasm idx eff
        if b then Ip.end_slot mem s idx eff else ok s) := by
  unfold Ip.expire_key
  rw [hfind, bind_ok]

/-- With no reassembly open, none expires. -/
theorem ip_expire_empty {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (inv : ReasmInv mem cfg s.reasm []) (now : U64) :
    Ip.expire mem s now = ok s := by
  have still : ∀ (left : Nat) (idx : Usize) (time : U64), s.reasm.count.val - idx.val = left →
      Ip.expire_loop mem s time idx = ok (s.host, s.reasm.memory, s.reasm.slots, s.reasm.count, s.reasm.data_max,
        s.reasm.holding, s.reasm.earliest, s.deferred_at, s.retry, s.failed_v6) := by
    intro left
    induction left with
    | zero =>
      intro idx time done
      have past : ¬ idx < s.reasm.count := by scalar_tac
      rw [Ip.expire_loop, ite_eq_right past]
    | succ left ih =>
      intro idx time more
      have inside : idx.val < s.reasm.count.val := by omega
      obtain ⟨_, _, slot⟩ := reasm_expired_spec mem cfg s.reasm [] idx time inv inside
      obtain ⟨due, found⟩ := slot.found
      obtain rfl : due = false := by
        cases due with
        | false => rfl
        | true =>
          obtain ⟨_, entry⟩ := found.on_expired rfl
          cases entry.mem
      obtain ⟨next, run, value⟩ := Library.ok_of_spec (UScalar.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
      have here : idx < s.reasm.count := inside
      rw [Ip.expire_loop, ite_eq_left here, found.ok_eq]
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, run]
      exact ih next time (by have : next.val = idx.val + 1 := value; omega)
  unfold Ip.expire
  rw [call_time_eq, bind_ok, still _ _ _ rfl, bind_ok]
  rfl

/-- What `Ip::expire_key` does for `key` at the time `eff`: the state `s1` after it, and the events
`pre` it refines from `q` to `q0`. -/
structure ExpireKeyPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (key : reasm.Key) (eff : U64)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q0 : Whole.State) (pre : List Whole.Ev) : Prop where
  run : Ip.expire_key mem s key eff = ok s1
  arrival_pre : ArrivalPre mem c e4 e6 g4 g6 eff.val s s1 q q0 pre
  inv : IpInv mem c e4 e6 g4 g6 s1 q0
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q0.reasm
  count : s1.reasm.count = s.reasm.count
  data_max : s1.reasm.data_max = s.reasm.data_max
  config : s1.host.config = s.host.config
  now_le : s1.host.now.val ≤ eff.val
  sent4 : q0.sent4 = q.sent4
  /-- When `key` has a reassembly, that one alone can end. -/
  own : (∃ r, (keyOf key, r) ∈ q.reasm) → pre = [] ∨
    ∃ (drops : List StackBoundary.Frame) (ev : Whole.Ev), pre = drops.map (Whole.Ev.outTooBig eff.val) ++ [ev] ∧ ExpiryOf ev eff.val (keyOf key)
  /-- Every other reassembly stays, unless `key` has none and that one is past its deadline. -/
  kept : ∀ e ∈ q.reasm, e.1 ≠ keyOf key → (∃ r, (keyOf key, r) ∈ q.reasm) ∨ eff.val < e.2.deadline → e ∈ q0.reasm
  /-- No reassembly of `key` is left past its deadline. -/
  unexpired : ∀ r, (keyOf key, r) ∈ q0.reasm → eff.val < r.deadline
  /-- When `key` had no reassembly, none at all is left past its deadline. -/
  none_due : (∀ r, (keyOf key, r) ∉ q.reasm) → ∀ e ∈ q0.reasm, eff.val < e.2.deadline

/-- The entries of the RFC table are at most as many as the slots: each has a slot, and no two of them have
one key. -/
theorem reasm_length_le {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    (hinv : ReasmInv mem cfg r qr) : qr.length ≤ r.count.val := by
  obtain ⟨ss, bs, hsl⟩ := hinv.wf.memSlices
  obtain ⟨_, _, slot_of⟩ := hinv.matchSlices ss bs hsl.slots_ref hsl.memory_ref
  have distinct : (qr.map Prod.fst).Nodup := List.pairwise_map.mpr hinv.pairwise
  have inside : qr.map Prod.fst ⊆ (ss.val.take r.count.val).map (fun sl => keyOf sl.key) := by
    intro k hk
    obtain ⟨⟨k', q⟩, hm, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, hi⟩ := slot_of k' q hm
    exact List.mem_map.mpr ⟨_, List.mem_take_iff_getElem.mpr
      ⟨i, Nat.lt_min.mpr ⟨hi.lt_count, hi.lt_len⟩, rfl⟩, hi.slot_matches.keyEq.symm⟩
  have := (List.subperm_of_subset distinct inside).length_le
  rw [List.length_map, List.length_map, List.length_take] at this
  exact this.trans (Nat.min_le_left _ _)

/-- `Ip::expire_key`: afterwards no reassembly of `key` is past its deadline at `eff`, and when `key` had
none before, no reassembly at all is; each one ended is one `expireReasm4` or `expireReasm6`. -/
theorem expire_key_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (hunf : ∀ e ∈ q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (key : reasm.Key) (hcanon : KeyCanonical key)
    (eff : U64) (heff_ge : s.host.now.val ≤ eff.val) (heff_lt : eff.val < U64.max) :
    ∃ s1 q0 pre, ExpireKeyPost mem c e4 e6 g4 g6 s q key eff s1 q0 pre := by
  obtain ⟨ss, bs, idx, hfind⟩ :=
    reasm_find_spec mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm key hinv.reasm hcanon
  have hle := hfind.le_count
  by_cases hlt : idx.val < s.reasm.count.val
  · obtain ⟨r_ent, hfound⟩ := hfind.found_at hlt
    obtain ⟨s1, q1, es, P⟩ :=
      ip_expire_step mem c e4 e6 g4 g6 s q eff idx hinv hinv6 hunf heff_ge heff_lt hlt
    have own : es = [] ∨
        ∃ (drops : List StackBoundary.Frame) (ev : Whole.Ev), es = drops.map (Whole.Ev.outTooBig eff.val) ++ [ev] ∧ ExpiryOf ev eff.val (keyOf key) := by
      have h := P.own ss hfind.slots_ref hfound.idx_lt
      rwa [hfound.key_eq] at h
    refine ⟨s1, q1, es, {
      run := ?_,
      arrival_pre := { ids := P.ids, expiries := P.expiries, none_expired := P.none_expired, now_eq := P.now_eq,
                       reasm_sub := P.reasm_sub, limit_kept := P.limit_kept },
      inv := P.inv, inv6 := P.inv6, count := P.count_eq, data_max := P.data_max_eq,
      config := P.inv.cfgEq.trans hinv.cfgEq.symm, now_le := P.now_le, sent4 := P.sent4_eq,
      unexpired := ?_, none_due := fun absent => absurd hfound.mem (absent r_ent),
      own := fun _ => own, kept := fun e he other _ => ?_ }⟩
    · have hne : ¬ idx = s.reasm.count := fun h => by rw [h] at hlt; exact Nat.lt_irrefl _ hlt
      rw [expire_key_run mem s key eff idx hfind.ok_eq, ite_eq_right hne]
      exact P.run
    · rcases (expiries_reasm P.ids.runs P.expiries).2.1 e he with stays | ⟨ev, hev, ends⟩
      · exact stays
      · rcases own with none_ | ⟨drops, ev', logged, ends'⟩
        · rw [none_] at hev; cases hev
        · rw [logged] at hev
          rcases List.mem_append.mp hev with drop | last
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp drop
            rcases ends with ⟨_, impossible⟩ | ⟨_, impossible⟩ <;> cases impossible
          · obtain rfl := List.mem_singleton.mp last
            exact absurd (ends.key_unique ends') other
    · have h := P.slot_unexpired ss hfind.slots_ref hfound.idx_lt hfound.active
      rw [hfound.key_eq] at h
      exact h
  · have hidx : idx = s.reasm.count := UScalar.eq_of_val_eq (by omega)
    obtain ⟨s1, q1, es, P⟩ :=
      ip_expire_spec mem c e4 e6 g4 g6 s q eff hinv hinv6 hunf heff_ge heff_lt
    refine ⟨s1, q1, es, {
      run := ?_,
      arrival_pre := { ids := P.ids, expiries := P.expiries, none_expired := P.none_expired, now_eq := P.now_eq,
                       reasm_sub := P.reasm_sub, limit_kept := P.limit_kept },
      inv := P.inv, inv6 := P.inv6, count := P.count_eq, data_max := P.data_max_eq,
      config := P.inv.cfgEq.trans hinv.cfgEq.symm, now_le := ?_, sent4 := P.sent4_eq,
      unexpired := fun r hr => P.not_due _ hr, none_due := fun _ => P.not_due,
      own := fun ⟨r, held⟩ => absurd held (hfind.missing hidx r), kept := fun e he _ stays => ?_ }⟩
    · rw [expire_key_run mem s key eff idx hfind.ok_eq, ite_eq_left hidx]
      exact P.run
    · by_cases hes : es = []
      · rw [P.none_expired hes]; exact heff_ge
      · exact le_of_eq (P.now_eq hes)
    · have later := stays.resolve_left fun ⟨r, held⟩ => hfind.missing hidx r held
      have spec := expiries_reasm P.ids.runs P.expiries
      rcases spec.2.1 e he with stays | ⟨ev, hev, ends⟩
      · exact stays
      · obtain ⟨⟨r, held, due, _⟩, _⟩ := spec.2.2 ev hev _ ends
        rw [pairwise_unique_val hinv.reasm.pairwise held he] at due
        omega

end IpLayerExpire

/-! ### What these calls may do to IP -/

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}

theorem ip_expire_key_moves (laws : MemLaws mem) {key : reasm.Key}
    (ran : Ip.expire_key mem ip key now = ok ip') : IpMoves mem now ip ip' := by
  unfold Ip.expire_key at ran
  obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · exact ip_expire_moves laws ran
  · obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    split at ran
    · exact ip_end_slot_moves laws ran
    · cases Library.ok_inj ran; exact .refl _

end IpLayerMoves
