import IpEngineSpec

/-!
# IPv4 reassembly: the engine meets the protocol spec's contract

RFC 791 3.2, RFC 1122 3.2.1.4 and 3.3.2, RFC 3168 5.3.

The protocol spec says what a reassembled datagram is
(`FictionetSpec.Ip.Ipv4Reassembly`) over decoded fragments. The engine keeps
pieces of octets and the offset-zero header. This file joins the two.

* `Held` relates one reassembly the engine holds to the fragment datagrams it
  was built from, with their arrival times. `Inv` states it for every IPv4
  reassembly of a machine. `transition_held` proves every engine transition
  keeps it, and that the list for a key only ever gains the packet that was
  just received for that key. `run_held` carries it over a whole run from the
  initial state.
* `reassembly_sound` proves that the datagram `Receive4.finish` dispatches has
  a meaning, that this meaning is an `Ipv4Reassembly` of the meanings of the
  fragments received for its key, and that those all arrived within the
  reassembly timeout (`Ipv4WithinTimeout`).
* `complete_delivered` and `delivers_576` are the delivery direction: when an
  aligned fragment that agrees with the end already known completes a
  datagram of at most 576 octets whose ECN codepoints may be combined, the
  engine can take it, and every result the engine relation allows delivers
  the reassembled datagram.

One thing stands between these theorems and an instance of
`Ipv4ReassemblyContract`. The contract is about a function of the held
fragments; the engine is a relation that chooses among overlapping octets, so
the theorems speak of every choice. The contract's `delivers_576` asks for
delivery only of sets whose More Fragments fragments carry a multiple of 8
octets, as `delivers_576` here does: the engine relation lets a misaligned
fragment be dropped or cut (`Irregular4`, `Shaped4`), which the protocol's
may-reject rule `fragmentMisaligned` allows.
-/

namespace IpSpec.Reassembly4

open FictionetSpec.Ip (byteAt be16 be32 slice v4Ihl v4TotalLength v4Identification v4DF v4MF
  v4FragmentOffset v4Ttl v4Protocol v4HeaderLen Ipv4Datagram Ipv4Header Ipv4Option ipv4Meaning
  Ipv4MustReject Ipv4HasError Ipv4Whole Ipv4Reassembly SameIpv4Datagram fragStart fragEnd
  EcnReassembly Ipv4WithinTimeout interpretAll frameIpv4Options ipv4OptionErrors
  interpretIpv4Option Ipv4OptionsError RawOption Ipv4Error)
open IpSpec.Interface (byteAt_append_left be16_eq be32_eq options_area beNat_slice4
  wellFormed4_iff)

/-! ## Octets -/

theorem byteAt_set (l : List UInt8) (i j : Nat) (v : UInt8) :
    byteAt (l.set i v) j = if j = i ∧ i < l.length then v.toNat else byteAt l j := by
  simp only [byteAt, List.getElem?_set]
  by_cases same : i = j
  · subst same
    by_cases inside : i < l.length
    · simp [inside]
    · simp [inside]
  · have other : ¬ (j = i ∧ i < l.length) := fun h => same h.1.symm
    simp [same, other]

theorem byteAt_take (l : List UInt8) (k i : Nat) (inside : i < k) :
    byteAt (l.take k) i = byteAt l i := by
  simp [byteAt, inside]

/-! ## The meaning of an accepted datagram -/

/-- The protocol spec's meaning of `p`, written out, for the interpreted
options `opts`. -/
def datagramOf (p : List UInt8) (opts : List Ipv4Option) : Ipv4Datagram :=
  { header :=
      { ihl := BitVec.ofNat 4 (v4Ihl p)
        tos := BitVec.ofNat 8 (FictionetSpec.Ip.v4Tos p)
        totalLength := BitVec.ofNat 16 (v4TotalLength p)
        identification := BitVec.ofNat 16 (v4Identification p)
        reservedFlag := FictionetSpec.Ip.v4ReservedFlag p
        df := v4DF p
        mf := v4MF p
        fragmentOffset := BitVec.ofNat 13 (v4FragmentOffset p)
        ttl := BitVec.ofNat 8 (v4Ttl p)
        protocol := BitVec.ofNat 8 (v4Protocol p)
        checksum := BitVec.ofNat 16 (FictionetSpec.Ip.v4Checksum p)
        src := BitVec.ofNat 32 (FictionetSpec.Ip.v4Src p)
        dst := BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst p)
        options := opts }
    payload := slice p (v4HeaderLen p) (v4TotalLength p - v4HeaderLen p) }

/-- The options of a datagram as the protocol spec interprets them. -/
def optionsOf (p : List UInt8) : List Ipv4Option :=
  match interpretAll (frameIpv4Options 20 (slice p 20 (v4HeaderLen p - 20))).items with
  | .ok opts => opts.map Prod.snd
  | .error _ => []

theorem meaning_of_parts (p : List UInt8) (len : 20 ≤ p.length) (ihl : 5 ≤ v4Ihl p)
    (total : v4HeaderLen p ≤ v4TotalLength p) (fits : v4TotalLength p ≤ p.length)
    (framed : (frameIpv4Options 20 (slice p 20 (v4HeaderLen p - 20))).error = none)
    (opts : List (Nat × Ipv4Option))
    (interpreted : interpretAll (frameIpv4Options 20 (slice p 20 (v4HeaderLen p - 20))).items =
      .ok opts) :
    ipv4Meaning p = some (datagramOf p (optionsOf p)) := by
  have cond : p.length ≥ 20 ∧ v4Ihl p ≥ 5 ∧ v4HeaderLen p ≤ v4TotalLength p ∧
      v4TotalLength p ≤ p.length ∧
      (frameIpv4Options 20 (slice p 20 (v4HeaderLen p - 20))).error = none :=
    ⟨len, ihl, total, fits, framed⟩
  unfold ipv4Meaning
  simp only [cond, and_self, ite_true, interpreted, optionsOf, datagramOf]

/-- A datagram that passes the engine's header and option checks has the
written-out meaning. -/
theorem meaning_accepted (p : List UInt8) (ok : WellFormed4 p) (sound : optionsFault4 p = none) :
    ipv4Meaning p = some (datagramOf p (optionsOf p)) := by
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff _ 20 _).mp sound
  obtain ⟨len, _, ihl, total, fits, _⟩ := ok
  rw [options_area] at framed interpreted
  exact meaning_of_parts p len ihl total fits framed opts interpreted

theorem interpretAll_ok (items : List (Nat × RawOption)) (opts : List (Nat × Ipv4Option))
    (h : interpretAll items = .ok opts) :
    ∀ q r, (q, r) ∈ items → ipv4OptionErrors q r = [] := by
  induction items generalizing opts with
  | nil => intro q r mem; cases mem
  | cons item rest ih =>
    obtain ⟨q0, r0⟩ := item
    simp only [interpretAll] at h
    cases hi : interpretIpv4Option q0 r0 with
    | error e => rw [hi] at h; cases h
    | ok o =>
      rw [hi] at h
      cases hr : interpretAll rest with
      | error e => rw [hr] at h; cases h
      | ok os =>
        intro q r mem
        rcases List.mem_cons.mp mem with same | later
        · cases same
          unfold interpretIpv4Option at hi
          split at hi
          · assumption
          · cases hi
        · exact ih os hr q r later

/-- RFC 791 3.2: a receiver "must accept any datagram that it can interpret".
A datagram that passes the engine's header and option checks breaks no rule
the protocol spec requires rejecting for. -/
theorem accepted_not_rejected (p : List UInt8) (ok : WellFormed4 p)
    (sound : optionsFault4 p = none) : ¬ Ipv4MustReject p := by
  rintro ⟨e, has, mandatory⟩
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff _ 20 _).mp sound
  rw [options_area] at framed interpreted
  have wf := (wellFormed4_iff p).mp ok
  have clear := interpretAll_ok _ _ interpreted
  cases e with
  | truncated => exact wf.1 has
  | badVersion => exact wf.2.1 has
  | badIhl => exact wf.2.2.1 has
  | badChecksum => exact wf.2.2.2.1 has
  | badTotalLength => exact wf.2.2.2.2 has
  | optionDuplicate => cases mandatory
  | twoSourceRoutes => cases mandatory
  | nonzeroPadding => cases mandatory
  | reservedFlag => cases mandatory
  | fragmentMisaligned => cases mandatory
  | _ =>
    have option := has.2
    unfold Ipv4OptionsError at option
    rcases option with fe | ⟨q, r, mem, among⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
    · rw [framed] at fe; cases fe
    · rw [clear q r mem] at among; cases among
    · cases eq
    · cases eq
    · cases eq

/-! ## What the engine holds

The engine keeps, for each reassembly, pieces of data and the offset-zero
header. `Held k R ps` says which received fragment datagrams `ps` (each with
its arrival time) the reassembly `R` under key `k` was built from: every one
passed the engine's checks, is a fragment with this key and arrived no earlier
than the reassembly started; every piece is the data of one of them (as it
came, or cut to whole 8-octet units, `Shaped4`) and every one of them has its
piece; the end, if known, is the end of one with More Fragments clear; and the
header, if known, is the header of one with offset zero. -/

structure Held (k : Key) (R : Reassembly) (ps : List (Nat × List UInt8)) : Prop where
  packets : ∀ tp ∈ ps, WellFormed4 tp.2 ∧ Clean4 tp.2 ∧ key4 tp.2 = k ∧
    ¬ (v4MF tp.2 = false ∧ v4FragmentOffset tp.2 = 0) ∧ R.first ≤ tp.1
  pieces : ∀ g ∈ R.fragments, ∃ tp ∈ ps, Shaped4 (piece4 tp.2) g
  used : ∀ tp ∈ ps, ∃ g ∈ R.fragments, Shaped4 (piece4 tp.2) g
  last : ∀ n, R.last = some n → ∃ tp ∈ ps, v4MF tp.2 = false ∧ (piece4 tp.2).finish = n
  zero : ∀ z, R.zero = some z → ∃ tp ∈ ps, v4FragmentOffset tp.2 = 0 ∧
    z.header = header4 tp.2 ∧ z.invoking = datagram4 tp.2

/-- The retained timeout quote comes from an actual offset-zero fragment,
including its More Fragments flag. -/
theorem zero_invoking {k : Key} {R : Reassembly} {ps : List (Nat × List UInt8)}
    (held : Held k R ps) {z : Zero} (known : R.zero = some z) :
    ∃ tp ∈ ps, WellFormed4 tp.2 ∧ Clean4 tp.2 ∧ v4FragmentOffset tp.2 = 0 ∧
      v4MF tp.2 = true ∧ z.invoking = datagram4 tp.2 := by
  obtain ⟨tp, member, offset, _, invoking⟩ := held.zero z known
  obtain ⟨ok, clean, _, fragmented, _⟩ := held.packets tp member
  refine ⟨tp, member, ok, clean, offset, ?_, invoking⟩
  cases flag : v4MF tp.2 with
  | false => exact False.elim (fragmented ⟨flag, offset⟩)
  | true => rfl

/-- What shaping keeps: the flags, the place, the ECN codepoint, and every
octet it keeps is the fragment's octet at that place. A last fragment is never
cut. -/
theorem shaped_facts {f g : Fragment} (h : Shaped4 f g) :
    g.more = f.more ∧ g.start = f.start ∧ g.ecn = f.ecn ∧ g.finish ≤ f.finish ∧
    (g.more = false → g = f) ∧
    ∀ (i : Nat) (byte : UInt8), g.bytes[i]? = some byte → f.bytes[i]? = some byte := by
  rcases h with same | ⟨odd, cut⟩
  · subst same
    exact ⟨rfl, rfl, rfl, Nat.le_refl _, fun _ => rfl, fun _ _ h => h⟩
  · subst cut
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · simp only [truncate8, Fragment.finish, List.length_take]
      omega
    · intro last
      exact absurd (fun more => by rw [show f.more = false from last] at more; cases more) odd
    · intro i byte kept
      simp only [truncate8, List.getElem?_take] at kept
      split at kept
      · exact kept
      · cases kept

theorem held_start (cfg : Config) (p : List UInt8) (b : LinkCast) (g : Fragment) (now : Nat)
    (ok : WellFormed4 p) (clean : Clean4 p)
    (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
    (shape : Shaped4 (piece4 p) g) :
    Held (key4 p) (accumulate now none g (zeroIf4 cfg p b g)) [(now, p)] := by
  obtain ⟨more, start, _, _, whole, _⟩ := shaped_facts shape
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tp mem
    have same : tp = (now, p) := by simpa using mem
    subst same
    exact ⟨ok, clean, rfl, fragmented, Nat.le_refl _⟩
  · intro g' mem
    have same : g' = g := by simpa [accumulate] using mem
    subst same
    exact ⟨(now, p), by simp, shape⟩
  · intro tp mem
    have same : tp = (now, p) := by simpa using mem
    subst same
    exact ⟨g, by simp [accumulate], shape⟩
  · intro n known
    simp only [accumulate, FinalEnd] at known
    split at known
    · cases known
    · rename_i notMore
      have final : g.more = false := by simpa using notMore
      have entire := whole final
      refine ⟨(now, p), by simp, ?_, ?_⟩
      · have : (piece4 p).more = false := by rw [← more]; exact final
        exact this
      · rw [← entire]; exact (Option.some.inj known)
  · intro z known
    by_cases first : g.start = 0
    · have header : zeroIf4 cfg p b g = some (zero4of cfg p b) := by simp [zeroIf4, first]
      simp only [accumulate, header] at known
      refine ⟨(now, p), by simp, ?_, ?_⟩
      · have origin : (piece4 p).start = 0 := by rw [← start]; exact first
        have scaled : 8 * v4FragmentOffset p = 0 := origin
        show v4FragmentOffset p = 0
        omega
      · cases known; exact ⟨rfl, rfl⟩
    · have header : zeroIf4 cfg p b g = none := by simp [zeroIf4, first]
      simp only [accumulate, header] at known
      cases known

theorem held_add (cfg : Config) (p : List UInt8) (b : LinkCast) (g : Fragment) (now : Nat)
    (r : Reassembly) (ps : List (Nat × List UInt8)) (held : Held (key4 p) r ps)
    (ok : WellFormed4 p) (clean : Clean4 p)
    (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
    (shape : Shaped4 (piece4 p) g) (started : r.first ≤ now) :
    Held (key4 p) (accumulate now (some r) g (zeroIf4 cfg p b g)) (ps ++ [(now, p)]) := by
  obtain ⟨more, start, _, _, whole, _⟩ := shaped_facts shape
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro tp mem
    rcases List.mem_append.mp mem with old | new
    · exact held.packets tp old
    · have same : tp = (now, p) := by simpa using new
      subst same
      exact ⟨ok, clean, rfl, fragmented, started⟩
  · intro g' mem
    simp only [accumulate, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | new
    · obtain ⟨tp, among, shaped⟩ := held.pieces g' old
      exact ⟨tp, List.mem_append_left _ among, shaped⟩
    · subst new
      exact ⟨(now, p), by simp, shape⟩
  · intro tp mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨g', among, shaped⟩ := held.used tp old
      exact ⟨g', by simp [accumulate, among], shaped⟩
    · have same : tp = (now, p) := by simpa using new
      subst same
      exact ⟨g, by simp [accumulate], shape⟩
  · intro n known
    simp only [accumulate, FinalEnd] at known
    split at known
    · obtain ⟨tp, among, facts⟩ := held.last n known
      exact ⟨tp, List.mem_append_left _ among, facts⟩
    · rename_i notMore
      have final : g.more = false := by simpa using notMore
      have entire := whole final
      refine ⟨(now, p), by simp, ?_, ?_⟩
      · have : (piece4 p).more = false := by rw [← more]; exact final
        exact this
      · rw [← entire]; exact (Option.some.inj known)
  · intro z known
    by_cases first : g.start = 0
    · have header : zeroIf4 cfg p b g = some (zero4of cfg p b) := by simp [zeroIf4, first]
      simp only [accumulate, header] at known
      refine ⟨(now, p), by simp, ?_, ?_⟩
      · have origin : (piece4 p).start = 0 := by rw [← start]; exact first
        have scaled : 8 * v4FragmentOffset p = 0 := origin
        show v4FragmentOffset p = 0
        omega
      · cases known; exact ⟨rfl, rfl⟩
    · have header : zeroIf4 cfg p b g = none := by simp [zeroIf4, first]
      simp only [accumulate, header] at known
      obtain ⟨tp, among, facts⟩ := held.zero z known
      exact ⟨tp, List.mem_append_left _ among, facts⟩

/-! ## Every step keeps it -/

def isV4 : Key → Bool
  | .v4 .. => true
  | .v6 .. => false

/-- Every IPv4 reassembly of the machine is `Held` by the fragments recorded
for its key, none of which arrived in the future. -/
def Inv (s : Machine) (hist : Key → List (Nat × List UInt8)) : Prop :=
  ∀ e ∈ s.slots, isV4 e.1 = true →
    Held e.1 e.2 (hist e.1) ∧ ∀ tp ∈ hist e.1, tp.1 ≤ s.now

theorem mem_put {s : Machine} {k : Key} {v : Option Reassembly} {e : Key × Reassembly}
    (h : e ∈ (s.put k v).slots) : (e ∈ s.slots ∧ e.1 ≠ k) ∨ (e.1 = k ∧ v = some e.2) := by
  simp only [Machine.put_eq, List.mem_append, List.mem_filter] at h
  rcases h with ⟨old, other⟩ | new
  · exact Or.inl ⟨old, by simpa using other⟩
  · cases v with
    | none => simp at new
    | some r =>
      have same : e = (k, r) := by simpa using new
      subst same
      exact Or.inr ⟨rfl, rfl⟩

theorem dispatch4_slots {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : s'.slots = s.slots := by
  cases d <;> simp [Machine.emit, Machine.deliver]

theorem dispatch6_slots {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') :
    s'.slots = s.slots := by
  cases d <;> simp [Machine.emit, Machine.deliver]

theorem icmpDrain_slots {cfg : Config} {s s' : Machine}
    (h : IcmpDrain cfg s s') : s'.slots = s.slots ∧ s'.now = s.now := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | control => rename_i ih; exact ih
  | error => rename_i ih; exact ih

/-- One received IPv4 datagram either adds no reassembly, or is a fragment
that passed the checks and whose piece was added to its key's reassembly. -/
theorem receive4_slots {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') :
    (∀ e ∈ s'.slots, e ∈ s.slots) ∨
    (∃ g, WellFormed4 p ∧ Clean4 p ∧ ¬ (v4MF p = false ∧ v4FragmentOffset p = 0) ∧
      Shaped4 (piece4 p) g ∧
      s'.slots = (s.put (key4 p)
        (some (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)))).slots) := by
  have removed : ∀ e ∈ (s.put (key4 p) none).slots, e ∈ s.slots := fun e mem =>
    (mem_put mem).elim (·.1) (fun h => by cases h.2)
  cases h with
  | keep =>
      exact Or.inr ⟨_, ‹WellFormed4 p›, ‹Clean4 p›,
        ‹¬ (v4MF p = false ∧ v4FragmentOffset p = 0)›, ‹Shaped4 _ _›, rfl⟩
  | whole =>
      rename_i dispatch
      left
      rw [dispatch4_slots dispatch]
      rcases ‹_ = _ ∨ (_ ∧ _ = _)› with h1 | ⟨_, h1⟩
      · subst h1; exact fun _ mem => mem
      · subst h1; exact removed
  | finish =>
      rename_i dispatch
      left
      rw [dispatch4_slots dispatch]
      exact removed
  | irregularAbandon => exact Or.inl removed
  | ecnConflict => exact Or.inl removed
  | finishOversize => exact Or.inl removed
  | _ => exact Or.inl (fun e mem => by simpa using mem)

theorem mem_put_v4 {s : Machine} {k : Key} {v : Option Reassembly} {e : Key × Reassembly}
    (h : e ∈ (s.put k v).slots) (other : isV4 k = false) (mine : isV4 e.1 = true) :
    e ∈ s.slots := by
  rcases mem_put h with old | new
  · exact old.1
  · rw [new.1, other] at mine; cases mine

/-- Receiving IPv6 adds no IPv4 reassembly. -/
theorem receive6_slots {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s') :
    ∀ e ∈ s'.slots, isV4 e.1 = true → e ∈ s.slots := by
  induction h with
  | upper => rename_i dispatch; rw [dispatch6_slots dispatch]; exact fun _ mem _ => mem
  | atomic => rename_i ih; exact ih
  | finish =>
      rename_i ih
      exact fun e mem mine => mem_put_v4 (ih e mem mine) rfl mine
  | _ =>
      first
        | exact fun e mem mine => mem_put_v4 mem rfl mine
        | exact fun e mem _ => by simpa using mem

theorem inv_of_subset {s s' : Machine} {hist : Key → List (Nat × List UInt8)}
    (sub : ∀ e ∈ s'.slots, isV4 e.1 = true → e ∈ s.slots) (later : s.now ≤ s'.now)
    (inv : Inv s hist) : Inv s' hist := by
  intro e mem mine
  obtain ⟨held, times⟩ := inv e (sub e mem mine) mine
  exact ⟨held, fun tp among => Nat.le_trans (times tp among) later⟩

/-- Every transition keeps the relation. The fragments recorded for a key
change only when a fragment is received for that key: it is appended, or it
starts the record afresh when no reassembly was held for the key. -/
theorem transition_held {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (fresh : Fresh cfg s)
    (hist : Key → List (Nat × List UInt8)) (inv : Inv s hist) :
    ∃ hist', Inv s' hist' ∧
      ∀ k, hist' k = hist k ∨ ∃ p b, m = .packet4 p b ∧ k = key4 p ∧
        (hist' k = hist k ++ [(s.now, p)] ∨ hist' k = [(s.now, p)]) := by
  have unchanged : ∀ {t : Machine}, (∀ e ∈ t.slots, isV4 e.1 = true → e ∈ s.slots) →
      s.now ≤ t.now → ∃ hist', Inv t hist' ∧
        ∀ k, hist' k = hist k ∨ ∃ p b, m = .packet4 p b ∧ k = key4 p ∧
          (hist' k = hist k ++ [(s.now, p)] ∨ hist' k = [(s.now, p)]) :=
    fun sub later => ⟨hist, inv_of_subset sub later inv, fun _ => Or.inl rfl⟩
  cases h with
  | packet4 middle after p b receive handled =>
      obtain ⟨slots, now⟩ := icmpDrain_slots handled
      have same : middle.now = s.now := (receive4_keeps receive).1
      rcases receive4_slots receive with sub | ⟨g, ok, clean, fragmented, shape, added⟩
      · exact unchanged (fun e mem _ => sub e (slots ▸ mem)) (by omega)
      · let record : List (Nat × List UInt8) :=
          match s.lookup (key4 p) with
          | some _ => hist (key4 p) ++ [(s.now, p)]
          | none => [(s.now, p)]
        refine ⟨fun k => if k = key4 p then record else hist k, ?_, ?_⟩
        · intro e mem mine
          rw [slots, added] at mem
          rcases mem_put mem with ⟨old, other⟩ | ⟨mineKey, new⟩
          · obtain ⟨held, times⟩ := inv e old mine
            have skip : (if e.1 = key4 p then record else hist e.1) = hist e.1 := by
              simp [other]
            simp only [skip]
            exact ⟨held, fun tp among => by have := times tp among; omega⟩
          · have pick : (if e.1 = key4 p then record else hist e.1) = record := by
              simp [mineKey]
            simp only [pick]
            have value := Option.some.inj new
            rw [mineKey, ← value]
            cases found : s.lookup (key4 p) with
            | none =>
                have recorded : record = [(s.now, p)] := by simp only [record, found]
                rw [recorded]
                refine ⟨held_start cfg p b g s.now ok clean fragmented shape, ?_⟩
                intro tp among
                have single : tp = (s.now, p) := by simpa using among
                subst single
                show s.now ≤ s'.now
                omega
            | some r =>
                have recorded : record = hist (key4 p) ++ [(s.now, p)] := by
                  simp only [record, found]
                rw [recorded]
                obtain ⟨e0, among0, key0, value0⟩ := lookup_mem found
                obtain ⟨held, times⟩ := inv e0 among0 (by rw [key0]; rfl)
                rw [key0, value0] at held
                rw [key0] at times
                have started : r.first ≤ s.now := by
                  have := (fresh e0 among0).1
                  rw [value0] at this
                  exact this
                refine ⟨held_add cfg p b g s.now r _ held ok clean fragmented shape started, ?_⟩
                intro tp among
                rcases List.mem_append.mp among with old | new
                · have := times tp old; omega
                · have single : tp = (s.now, p) := by simpa using new
                  subst single
                  show s.now ≤ s'.now
                  omega
        · intro k
          by_cases mineKey : k = key4 p
          · right
            refine ⟨p, b, rfl, mineKey, ?_⟩
            have pick : (if k = key4 p then record else hist k) = record := by simp [mineKey]
            simp only [pick]
            cases found : s.lookup (key4 p) with
            | none => right; simp only [record, found]
            | some r => left; rw [mineKey]; simp only [record, found]
          · left; simp [mineKey]
  | packet6 =>
      rename_i receive handled
      obtain ⟨slots, now⟩ := icmpDrain_slots handled
      have same := (receive6_keeps receive).1
      exact unchanged (fun e mem mine => receive6_slots receive e (slots ▸ mem) mine) (by omega)
  | tick =>
      rename_i later handled
      obtain ⟨slots, clock⟩ := icmpDrain_slots handled
      refine unchanged (fun e mem _ => ?_) (by rw [clock]; exact later)
      rw [slots] at mem
      simp only [Machine.tick_eq, List.mem_filter] at mem
      exact mem.1
  | tickFull =>
      rename_i later _
      refine unchanged (fun e mem _ => ?_) later
      simp only [Machine.expire_eq, List.mem_filter] at mem
      exact mem.1
  | portUnreachable4 =>
      rename_i handled
      obtain ⟨slots, clock⟩ := icmpDrain_slots handled
      refine unchanged (fun e mem _ => ?_) (by rw [clock]; simp [Machine.forgetDelivery])
      rw [slots] at mem
      simpa [Machine.forgetDelivery] using mem
  | portUnreachable6 =>
      rename_i handled
      obtain ⟨slots, clock⟩ := icmpDrain_slots handled
      refine unchanged (fun e mem _ => ?_) (by rw [clock]; simp [Machine.forgetDelivery])
      rw [slots] at mem
      simpa [Machine.forgetDelivery] using mem
  | finishFull4 =>
      exact unchanged (fun e mem _ => (mem_put mem).elim (·.1) (fun h => by cases h.2))
        (Nat.le_refl _)
  | _ => exact unchanged (fun _ mem _ => mem) (Nat.le_refl _)

/-- The initial state holds no reassembly. -/
theorem initial_held {cfg : Config} {s : Machine} (h : Initial cfg s) :
    Inv s (fun _ => []) ∧ Fresh cfg s := by
  have empty : s.slots = [] := h.2.1
  constructor
  · intro e mem; rw [empty] at mem; cases mem
  · intro e mem; rw [empty] at mem; cases mem

/-- Over every run of the engine from a state where the relation holds, it
still holds, for some record of received fragments. -/
theorem run_held {cfg : Config} (valid : cfg.Valid) {s s' : Machine} (run : Run cfg s s')
    (fresh : Fresh cfg s) (hist : Key → List (Nat × List UInt8)) (inv : Inv s hist) :
    Fresh cfg s' ∧ ∃ hist', Inv s' hist' := by
  induction run with
  | refl => exact ⟨fresh, hist, inv⟩
  | step m first next ih =>
      obtain ⟨freshMid, histMid, invMid⟩ := ih
      obtain ⟨hist', inv', _⟩ := transition_held next freshMid histMid invMid
      exact ⟨transition_fresh valid next freshMid, hist', inv'⟩

/-! ## The reassembled datagram has the meaning RFC 791 3.2 gives it -/

theorem byteAt_lt (b : List UInt8) (i : Nat) : byteAt b i < 256 := by
  unfold byteAt
  cases b[i]? with
  | none => simp
  | some v => simpa using v.toNat_lt

theorem drop_set_lt (l : List UInt8) (j m : Nat) (v : UInt8) (h : j < m) :
    (l.set j v).drop m = l.drop m := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_drop, List.getElem?_set]
  have other : ¬ j = m + i := by omega
  simp [other]

/-- Each header octet of the datagram the engine rebuilds: Type of Service
takes the combined ECN codepoint, Total Length the whole length, the flags
octet keeps only the reserved bit and Don't Fragment, the offset is zero, and
every other octet is the offset-zero fragment's. -/
theorem byteAt_rebuilt (h out : List UInt8) (n code i : Nat) (len : 20 ≤ h.length)
    (hi : i < h.length) :
    byteAt (reassembledEcn4 h n code ++ out) i =
      if i = 1 then (byteAt h 1 / 4 * 4 + code) % 256
      else if i = 2 then (h.length + n) / 256 % 256
      else if i = 3 then (h.length + n) % 256
      else if i = 6 then (byteAt h 6 / 64 * 64) % 256
      else if i = 7 then 0
      else byteAt h i := by
  have lenH : (reassembledEcn4 h n code).length = h.length := by
    simp [reassembledEcn4, reassembled4]
  rw [byteAt_append_left _ _ _ (by rw [lenH]; exact hi)]
  have c1 : 1 < h.length := by omega
  have c2 : 2 < h.length := by omega
  have c3 : 3 < h.length := by omega
  have c6 : 6 < h.length := by omega
  have c7 : 7 < h.length := by omega
  simp only [reassembledEcn4, reassembled4, byteAt_set, List.length_set, c1, c2, c3, c6, c7,
    and_true, UInt8.toNat_ofNat']
  by_cases e1 : i = 1
  · simp [e1]
  by_cases e7 : i = 7
  · simp [e7]
  by_cases e6 : i = 6
  · simp [e6]
  by_cases e3 : i = 3
  · simp [e3]
  by_cases e2 : i = 2
  · simp [e2]
  simp [e1, e2, e3, e6, e7]

/-- The reassembled datagram as RFC 791 3.2 describes it: the offset-zero
fragment's header with More Fragments and the offset cleared and "TL <-
TDL+(IHL*4)", the combined ECN codepoint (RFC 3168 5.3) beside the first
fragment's DSCP, and the reassembled data. -/
def rebuilt (p0 : List UInt8) (n code : Nat) (out : List UInt8) : Ipv4Datagram :=
  { header :=
      { ihl := BitVec.ofNat 4 (v4Ihl p0)
        tos := BitVec.ofNat 8 (byteAt p0 1 / 4 * 4 + code)
        totalLength := BitVec.ofNat 16 (v4Ihl p0 * 4 + n)
        identification := BitVec.ofNat 16 (v4Identification p0)
        reservedFlag := FictionetSpec.Ip.v4ReservedFlag p0
        df := v4DF p0
        mf := false
        fragmentOffset := BitVec.ofNat 13 0
        ttl := BitVec.ofNat 8 (v4Ttl p0)
        protocol := BitVec.ofNat 8 (v4Protocol p0)
        checksum := BitVec.ofNat 16 (FictionetSpec.Ip.v4Checksum p0)
        src := BitVec.ofNat 32 (FictionetSpec.Ip.v4Src p0)
        dst := BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst p0)
        options := optionsOf p0 }
    payload := out }

/-- The octets the engine dispatches at `Receive4.finish` (the rebuilt header
followed by the reassembled data) have a meaning in the protocol spec, and it
is `rebuilt`. -/
theorem meaning_rebuilt (p0 : List UInt8) (ok : WellFormed4 p0)
    (sound : optionsFault4 p0 = none) (n code : Nat) (out : List UInt8)
    (length : out.length = n) (sized : v4Ihl p0 * 4 + n ≤ 65535) (ecn : code < 4) :
    ipv4Meaning (reassembledEcn4 (header4 p0) n code ++ out) = some (rebuilt p0 n code out) := by
  obtain ⟨framed, opts, interpreted⟩ := (optionFault_none_iff _ 20 _).mp sound
  rw [options_area] at framed interpreted
  simp only [v4HeaderLen] at framed interpreted
  obtain ⟨len, _, ihl, total, fits, _⟩ := ok
  have L : (header4 p0).length = v4Ihl p0 * 4 := by
    simp only [header4, List.length_take]; omega
  have lenH : (reassembledEcn4 (header4 p0) n code).length = v4Ihl p0 * 4 := by
    simp [reassembledEcn4, reassembled4, L]
  have t1 := byteAt_lt p0 1
  have t6 := byteAt_lt p0 6
  have byte : ∀ i, i < v4Ihl p0 * 4 →
      byteAt (reassembledEcn4 (header4 p0) n code ++ out) i =
        if i = 1 then byteAt p0 1 / 4 * 4 + code
        else if i = 2 then (v4Ihl p0 * 4 + n) / 256
        else if i = 3 then (v4Ihl p0 * 4 + n) % 256
        else if i = 6 then byteAt p0 6 / 64 * 64
        else if i = 7 then 0
        else byteAt p0 i := by
    intro i hi
    rw [byteAt_rebuilt _ _ _ _ _ (by omega) (by omega), L]
    have h1 : byteAt (header4 p0) 1 = byteAt p0 1 := byteAt_take p0 _ 1 (by omega)
    have h6 : byteAt (header4 p0) 6 = byteAt p0 6 := byteAt_take p0 _ 6 (by omega)
    have hi' : byteAt (header4 p0) i = byteAt p0 i := byteAt_take p0 _ i hi
    rw [h1, h6, hi', Nat.mod_eq_of_lt (by omega : byteAt p0 1 / 4 * 4 + code < 256),
      Nat.mod_eq_of_lt (by omega : (v4Ihl p0 * 4 + n) / 256 < 256),
      Nat.mod_eq_of_lt (by omega : byteAt p0 6 / 64 * 64 < 256)]
  have slices : slice (reassembledEcn4 (header4 p0) n code ++ out) 20 (v4Ihl p0 * 4 - 20) =
      slice p0 20 (v4Ihl p0 * 4 - 20) := by
    have kept : (reassembledEcn4 (header4 p0) n code).drop 20 = (header4 p0).drop 20 := by
      simp only [reassembledEcn4, reassembled4]
      rw [drop_set_lt _ 1 20 _ (by omega), drop_set_lt _ 7 20 _ (by omega),
        drop_set_lt _ 6 20 _ (by omega), drop_set_lt _ 3 20 _ (by omega),
        drop_set_lt _ 2 20 _ (by omega)]
    have area := options_area p0
    simp only [v4HeaderLen] at area
    unfold slice
    rw [List.drop_append_of_le_length (by omega), kept, area,
      List.take_append_of_le_length (by simp [slice]; omega)]
    simp [slice]
  have data : slice (reassembledEcn4 (header4 p0) n code ++ out) (v4Ihl p0 * 4)
      (v4Ihl p0 * 4 + n - v4Ihl p0 * 4) = out := by
    unfold slice
    rw [← lenH, List.drop_left, Nat.add_sub_cancel_left, ← length, List.take_length]
  have lenB : (reassembledEcn4 (header4 p0) n code ++ out).length = v4Ihl p0 * 4 + n := by
    rw [List.length_append, lenH, length]
  generalize reassembledEcn4 (header4 p0) n code ++ out = B at *
  have a0 : byteAt B 0 = byteAt p0 0 := by simpa using byte 0 (by omega)
  have a1 : byteAt B 1 = byteAt p0 1 / 4 * 4 + code := by simpa using byte 1 (by omega)
  have a2 : byteAt B 2 = (v4Ihl p0 * 4 + n) / 256 := by simpa using byte 2 (by omega)
  have a3 : byteAt B 3 = (v4Ihl p0 * 4 + n) % 256 := by simpa using byte 3 (by omega)
  have a4 : byteAt B 4 = byteAt p0 4 := by simpa using byte 4 (by omega)
  have a5 : byteAt B 5 = byteAt p0 5 := by simpa using byte 5 (by omega)
  have a6 : byteAt B 6 = byteAt p0 6 / 64 * 64 := by simpa using byte 6 (by omega)
  have a7 : byteAt B 7 = 0 := by simpa using byte 7 (by omega)
  have a8 : byteAt B 8 = byteAt p0 8 := by simpa using byte 8 (by omega)
  have a9 : byteAt B 9 = byteAt p0 9 := by simpa using byte 9 (by omega)
  have a10 : byteAt B 10 = byteAt p0 10 := by simpa using byte 10 (by omega)
  have a11 : byteAt B 11 = byteAt p0 11 := by simpa using byte 11 (by omega)
  have a12 : byteAt B 12 = byteAt p0 12 := by simpa using byte 12 (by omega)
  have a13 : byteAt B 13 = byteAt p0 13 := by simpa using byte 13 (by omega)
  have a14 : byteAt B 14 = byteAt p0 14 := by simpa using byte 14 (by omega)
  have a15 : byteAt B 15 = byteAt p0 15 := by simpa using byte 15 (by omega)
  have a16 : byteAt B 16 = byteAt p0 16 := by simpa using byte 16 (by omega)
  have a17 : byteAt B 17 = byteAt p0 17 := by simpa using byte 17 (by omega)
  have a18 : byteAt B 18 = byteAt p0 18 := by simpa using byte 18 (by omega)
  have a19 : byteAt B 19 = byteAt p0 19 := by simpa using byte 19 (by omega)
  have eIhl : v4Ihl B = v4Ihl p0 := by simp only [v4Ihl, a0]
  have eTos : FictionetSpec.Ip.v4Tos B = byteAt p0 1 / 4 * 4 + code := by
    simp only [FictionetSpec.Ip.v4Tos, a1]
  have eTl : v4TotalLength B = v4Ihl p0 * 4 + n := by
    simp only [v4TotalLength, be16_eq, Nat.reduceAdd, a2, a3]; omega
  have eId : v4Identification B = v4Identification p0 := by
    simp only [v4Identification, be16_eq, Nat.reduceAdd, a4, a5]
  have eRes : FictionetSpec.Ip.v4ReservedFlag B = FictionetSpec.Ip.v4ReservedFlag p0 := by
    have bit : byteAt p0 6 / 64 * 64 / 128 % 2 = byteAt p0 6 / 128 % 2 := by omega
    simp only [FictionetSpec.Ip.v4ReservedFlag, a6, bit]
  have eDf : v4DF B = v4DF p0 := by
    have bit : byteAt p0 6 / 64 * 64 / 64 % 2 = byteAt p0 6 / 64 % 2 := by omega
    simp only [v4DF, a6, bit]
  have eMf : v4MF B = false := by
    have bit : byteAt p0 6 / 64 * 64 / 32 % 2 = 0 := by omega
    simp [v4MF, a6, bit]
  have eOff : v4FragmentOffset B = 0 := by
    simp only [v4FragmentOffset, be16_eq, Nat.reduceAdd, a6, a7]; omega
  have eTtl : v4Ttl B = v4Ttl p0 := by simp only [v4Ttl, a8]
  have eProto : v4Protocol B = v4Protocol p0 := by simp only [v4Protocol, a9]
  have eCk : FictionetSpec.Ip.v4Checksum B = FictionetSpec.Ip.v4Checksum p0 := by
    simp only [FictionetSpec.Ip.v4Checksum, be16_eq, Nat.reduceAdd, a10, a11]
  have eSrc : FictionetSpec.Ip.v4Src B = FictionetSpec.Ip.v4Src p0 := by
    simp only [FictionetSpec.Ip.v4Src, be32_eq, Nat.reduceAdd, a12, a13, a14, a15]
  have eDst : FictionetSpec.Ip.v4Dst B = FictionetSpec.Ip.v4Dst p0 := by
    simp only [FictionetSpec.Ip.v4Dst, be32_eq, Nat.reduceAdd, a16, a17, a18, a19]
  have eOpts : optionsOf B = optionsOf p0 := by
    simp only [optionsOf, v4HeaderLen, eIhl, slices]
  have meaning := meaning_of_parts B (by omega) (by rw [eIhl]; exact ihl)
    (by simp only [v4HeaderLen, eIhl, eTl]; omega) (by rw [eTl, lenB])
    (by simp only [v4HeaderLen, eIhl, slices]; exact framed) opts
    (by simp only [v4HeaderLen, eIhl, slices]; exact interpreted)
  rw [meaning]
  simp only [datagramOf, rebuilt, eOpts, v4HeaderLen, eIhl, eTos, eTl, eId, eRes, eDf, eMf,
    eOff, eTtl, eProto, eCk, eSrc, eDst, data]

/-! ## Soundness: what the engine delivers is a reassembly of what it received -/

/-- The protocol spec's meaning of an accepted datagram. -/
abbrev meaningOf (p : List UInt8) : Ipv4Datagram := datagramOf p (optionsOf p)

theorem fragStart_of (p : List UInt8) : fragStart (meaningOf p) = 8 * v4FragmentOffset p := by
  simp only [fragStart, meaningOf, datagramOf, BitVec.toNat_ofNat, v4FragmentOffset,
    Nat.reducePow]
  omega

theorem fragEnd_of (p : List UInt8) : fragEnd (meaningOf p) = (piece4 p).finish := by
  unfold fragEnd
  rw [fragStart_of]
  rfl

theorem ecn_of (p : List UInt8) : (meaningOf p).header.tos.toNat % 4 = (piece4 p).ecn := by
  simp only [meaningOf, datagramOf, BitVec.toNat_ofNat, FictionetSpec.Ip.v4Tos, piece4,
    Nat.reducePow]
  omega

theorem ihl_of (p : List UInt8) : (meaningOf p).header.ihl.toNat = v4Ihl p := by
  simp only [meaningOf, datagramOf, BitVec.toNat_ofNat, v4Ihl, Nat.reducePow]
  omega

theorem src_of (p : List UInt8) :
    FictionetSpec.Ip.v4Src p = FictionetSpec.Ip.beNat (source4 p) 0 4 :=
  (beNat_slice4 p 12).symm

theorem dst_of (p : List UInt8) :
    FictionetSpec.Ip.v4Dst p = FictionetSpec.Ip.beNat (destination4 p) 0 4 :=
  (beNat_slice4 p 16).symm

/-- RFC 3168 5.3 looks only at which codepoints occur. -/
theorem ecn_congr {a b : List Nat} {result : Nat} (same : ∀ c, c ∈ a ↔ c ∈ b)
    (h : EcnReassembly a result) : EcnReassembly b result :=
  ⟨h.1,
    fun three => ⟨fun zero => (h.2.1 ((same 3).mpr three)).1 ((same 0).mpr zero),
      (h.2.1 ((same 3).mpr three)).2⟩,
    fun code among all => h.2.2 code ((same code).mpr among)
      (fun c present => all c ((same c).mp present))⟩

/-- The fragments of a record, decoded, with their arrival times. -/
def timed (ps : List (Nat × List UInt8)) : List (Nat × Ipv4Datagram) :=
  ps.filterMap (fun tp => (ipv4Meaning tp.2).map (fun d => (tp.1, d)))

theorem timed_snd (ps : List (Nat × List UInt8)) :
    (timed ps).map Prod.snd = ps.filterMap (fun tp => ipv4Meaning tp.2) := by
  induction ps with
  | nil => rfl
  | cons tp rest ih =>
    simp only [timed, List.filterMap_cons] at ih ⊢
    cases ipv4Meaning tp.2 with
    | none => simpa using ih
    | some d => simpa using ih

/-- RFC 791 3.2 and RFC 3168 5.3. If the reassembly `R` is held by the
fragments `ps` and is complete, then the octets the engine dispatches (the
rebuilt header followed by the data it chose) have a meaning, and that
meaning is an `Ipv4Reassembly` of the meanings of `ps`. -/
theorem held_sound {k : Key} {R : Reassembly} {ps : List (Nat × List UInt8)}
    (held : Held k R ps) {n : Nat} {z : Zero} {out : List UInt8} {code : Nat}
    (done : Finished R n z) (sized : z.header.length + n ≤ 65535)
    (reassembled : Reassembles R.fragments n out) (ecn : ReassemblyEcn R.fragments code) :
    ∃ r, ipv4Meaning (reassembledEcn4 z.header n code ++ out) = some r ∧
      Ipv4Reassembly (ps.filterMap (fun tp => ipv4Meaning tp.2)) r := by
  obtain ⟨lastKnown, complete, zeroKnown⟩ := done
  obtain ⟨tp0, among0, offset0, header0, _⟩ := held.zero z zeroKnown
  obtain ⟨tpl, amongl, mfl, finishl⟩ := held.last n lastKnown
  obtain ⟨ok0, clean0, key0, _, _⟩ := held.packets tp0 among0
  have L : (header4 tp0.2).length = v4Ihl tp0.2 * 4 := by
    obtain ⟨len, _, ihl, total, fits, _⟩ := ok0
    simp only [header4, List.length_take]; omega
  rw [header0] at sized ⊢
  rw [L] at sized
  have small := byteAt_lt tp0.2 1
  have code4 : code < 4 := ecn.1
  have meaning := meaning_rebuilt tp0.2 ok0 clean0.1 n code out reassembled.1 sized code4
  refine ⟨_, meaning, ?_⟩
  have mem_of : ∀ tp ∈ ps, meaningOf tp.2 ∈ ps.filterMap (fun tp => ipv4Meaning tp.2) := by
    intro tp among
    obtain ⟨ok, clean, _⟩ := held.packets tp among
    exact List.mem_filterMap.mpr ⟨tp, among, meaning_accepted tp.2 ok clean.1⟩
  have of_mem : ∀ f ∈ ps.filterMap (fun tp => ipv4Meaning tp.2),
      ∃ tp ∈ ps, f = meaningOf tp.2 := by
    intro f mem
    obtain ⟨tp, among, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨ok, clean, _⟩ := held.packets tp among
    rw [meaning_accepted tp.2 ok clean.1] at eq
    exact ⟨tp, among, (Option.some.inj eq).symm⟩
  refine ⟨?_, n, meaningOf tp0.2, meaningOf tpl.2, ?_, mem_of tp0 among0, ?_,
    mem_of tpl amongl, mfl, ?_, ?_, ?_, ?_, ?_, ?_, reassembled.1, ?_⟩
  · intro f mem
    obtain ⟨tp, among, rfl⟩ := of_mem f mem
    obtain ⟨ok, clean, _, fragment, _⟩ := held.packets tp among
    refine ⟨fun whole => fragment ⟨whole.2, ?_⟩, tp.2, accepted_not_rejected tp.2 ok clean.1,
      meaning_accepted tp.2 ok clean.1⟩
    have start := fragStart_of tp.2
    have zero : (meaningOf tp.2).header.fragmentOffset.toNat = 0 := whole.1
    unfold fragStart at start
    omega
  · intro a ina c inc
    obtain ⟨ta, amonga, rfl⟩ := of_mem a ina
    obtain ⟨tc, amongc, rfl⟩ := of_mem c inc
    have keys : key4 ta.2 = key4 tc.2 :=
      (held.packets ta amonga).2.2.1.trans (held.packets tc amongc).2.2.1.symm
    simp only [key4, Key.v4.injEq] at keys
    obtain ⟨src, dst, protocol, identification⟩ := keys
    refine ⟨?_, ?_, ?_, ?_⟩
    · show BitVec.ofNat 32 (FictionetSpec.Ip.v4Src ta.2) =
        BitVec.ofNat 32 (FictionetSpec.Ip.v4Src tc.2)
      rw [src_of, src_of, src]
    · show BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst ta.2) =
        BitVec.ofNat 32 (FictionetSpec.Ip.v4Dst tc.2)
      rw [dst_of, dst_of, dst]
    · show BitVec.ofNat 8 (v4Protocol ta.2) = BitVec.ofNat 8 (v4Protocol tc.2)
      rw [protocol]
    · show BitVec.ofNat 16 (v4Identification ta.2) = BitVec.ofNat 16 (v4Identification tc.2)
      rw [identification]
  · rw [fragStart_of, offset0]
  · rw [fragEnd_of]; exact finishl
  · intro i inside
    obtain ⟨n', known, covered⟩ := complete
    have same : n' = n := Option.some.inj (known.symm.trans lastKnown)
    subst same
    obtain ⟨g, among, from', to'⟩ := covered i inside
    obtain ⟨tp, amongp, shaped⟩ := held.pieces g among
    obtain ⟨_, start, _, finish, _, _⟩ := shaped_facts shaped
    have origin : (piece4 tp.2).start = 8 * v4FragmentOffset tp.2 := rfl
    refine ⟨meaningOf tp.2, mem_of tp amongp, ?_, ?_⟩
    · rw [fragStart_of]; omega
    · rw [fragEnd_of]; omega
  · rw [ihl_of]; exact sized
  · have result : (rebuilt tp0.2 n code out).header.tos.toNat % 4 = code := by
      simp only [rebuilt, BitVec.toNat_ofNat, Nat.reducePow]
      omega
    rw [result]
    refine ecn_congr (fun c => ?_) ecn
    simp only [List.mem_map]
    constructor
    · rintro ⟨g, among, rfl⟩
      obtain ⟨tp, amongp, shaped⟩ := held.pieces g among
      exact ⟨meaningOf tp.2, mem_of tp amongp, by
        rw [ecn_of]; exact (shaped_facts shaped).2.2.1.symm⟩
    · rintro ⟨f, among, rfl⟩
      obtain ⟨tp, amongp, rfl⟩ := of_mem f among
      obtain ⟨g, amongg, shaped⟩ := held.used tp amongp
      exact ⟨g, amongg, by rw [ecn_of]; exact (shaped_facts shaped).2.2.1⟩
  · simp only [rebuilt, meaningOf, datagramOf, BitVec.toNat_ofNat, FictionetSpec.Ip.v4Tos,
      Nat.reducePow]
    omega
  · rw [ihl_of]; rfl
  · intro i inside
    have valid : i < out.length := by rw [reassembled.1]; exact inside
    have present : out[i]? = some out[i] := List.getElem?_eq_getElem valid
    obtain ⟨g, among, holds⟩ := reassembled.2 i _ present
    unfold Fragment.byteAt at holds
    split at holds
    · rename_i from'
      obtain ⟨tp, amongp, shaped⟩ := held.pieces g among
      obtain ⟨_, start, _, _, _, bytes⟩ := shaped_facts shaped
      have original := bytes _ _ holds
      obtain ⟨within, _⟩ := List.getElem?_eq_some_iff.mp original
      have origin : (piece4 tp.2).start = 8 * v4FragmentOffset tp.2 := rfl
      have finish : (piece4 tp.2).finish = (piece4 tp.2).start + (piece4 tp.2).bytes.length :=
        rfl
      refine ⟨meaningOf tp.2, mem_of tp amongp, ?_, ?_, ?_⟩
      · rw [fragStart_of]; omega
      · rw [fragEnd_of]; omega
      · show out[i]? = (piece4 tp.2).bytes[i - fragStart (meaningOf tp.2)]?
        have index : i - fragStart (meaningOf tp.2) = i - g.start := by
          rw [fragStart_of]; omega
        rw [index, present, original]
    · cases holds

/-- RFC 1122 3.3.2: every fragment of a reassembly the engine still holds
arrived less than the reassembly timeout after the first. -/
theorem held_within {k : Key} {R : Reassembly} {ps : List (Nat × List UInt8)}
    (held : Held k R ps) (timeout now : Nat) (times : ∀ tp ∈ ps, tp.1 ≤ now)
    (alive : now < R.first + timeout) : Ipv4WithinTimeout timeout (timed ps) := by
  intro a ina c inc
  obtain ⟨ta, amonga, ea⟩ := List.mem_filterMap.mp ina
  obtain ⟨tc, amongc, ec⟩ := List.mem_filterMap.mp inc
  have firstA : a.1 = ta.1 := by
    cases found : ipv4Meaning ta.2 with
    | none => rw [found] at ea; cases ea
    | some d => rw [found] at ea; cases ea; rfl
  have firstC : c.1 = tc.1 := by
    cases found : ipv4Meaning tc.2 with
    | none => rw [found] at ec; cases ec
    | some d => rw [found] at ec; cases ec; rfl
  have started := (held.packets ta amonga).2.2.2.2
  have arrived := times tc amongc
  omega

/-- The fragments received for the key of `p` that the engine holds, with `p`
itself, which arrives now. -/
def received (s : Machine) (hist : Key → List (Nat × List UInt8)) (p : List UInt8) :
    List (Nat × List UInt8) :=
  (match s.lookup (key4 p) with
   | some _ => hist (key4 p)
   | none => []) ++ [(s.now, p)]

/-- With the arriving fragment, the engine's reassembly for its key is held
by the fragments received for it, none of which arrived in the future, and
its timer has not run out. -/
theorem held_arriving {cfg : Config} (valid : cfg.Valid) {s : Machine}
    {hist : Key → List (Nat × List UInt8)} (inv : Inv s hist) (fresh : Fresh cfg s)
    {p : List UInt8} (b : LinkCast) {g : Fragment} (ok : WellFormed4 p) (clean : Clean4 p)
    (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
    (shape : Shaped4 (piece4 p) g) :
    Held (key4 p) (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g))
        (received s hist p) ∧
      (∀ tp ∈ received s hist p, tp.1 ≤ s.now) ∧
      s.now < (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).first +
        cfg.timeout4 := by
  have positive := valid.timeout4
  cases found : s.lookup (key4 p) with
  | none =>
      have record : received s hist p = [(s.now, p)] := by simp [received, found]
      rw [record]
      refine ⟨held_start cfg p b g s.now ok clean fragmented shape, ?_, ?_⟩
      · intro tp among
        have single : tp = (s.now, p) := by simpa using among
        subst single
        exact Nat.le_refl _
      · show s.now < s.now + cfg.timeout4
        omega
  | some r =>
      have record : received s hist p = hist (key4 p) ++ [(s.now, p)] := by
        simp [received, found]
      rw [record]
      obtain ⟨e0, among0, key0, value0⟩ := lookup_mem found
      obtain ⟨held, times⟩ := inv e0 among0 (by rw [key0]; rfl)
      rw [key0, value0] at held
      rw [key0] at times
      obtain ⟨started, alive⟩ := fresh e0 among0
      rw [value0] at started alive
      rw [key0] at alive
      refine ⟨held_add cfg p b g s.now r _ held ok clean fragmented shape started, ?_, ?_⟩
      · intro tp among
        rcases List.mem_append.mp among with old | new
        · exact times tp old
        · have single : tp = (s.now, p) := by simpa using new
          subst single
          exact Nat.le_refl _
      · exact alive

/-- RFC 791 3.2, RFC 1122 3.3.2 and RFC 3168 5.3, for the engine. The premises
are those of `Receive4.finish`, in a state where the relation `Inv` holds
(`run_held`: every state the engine reaches). The datagram the engine then
dispatches has a meaning in the protocol spec; that meaning is an
`Ipv4Reassembly` of the meanings of the fragments received for its key; and
those all arrived within the reassembly timeout. This is the `sound` field of
`Ipv4ReassemblyContract`, with the engine's choice of data and ECN codepoint in
place of a function. -/
theorem reassembly_sound {cfg : Config} (valid : cfg.Valid) {s : Machine}
    {hist : Key → List (Nat × List UInt8)} (inv : Inv s hist) (fresh : Fresh cfg s)
    {p : List UInt8} (b : LinkCast) {g : Fragment} {n : Nat} {z : Zero} {out : List UInt8}
    {code : Nat} (ok : WellFormed4 p) (clean : Clean4 p)
    (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
    (shape : Shaped4 (piece4 p) g)
    (done : Finished (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)) n z)
    (sized : z.header.length + n ≤ limit4 cfg)
    (reassembled : Reassembles
      (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments n out)
    (ecn : ReassemblyEcn
      (accumulate s.now (s.lookup (key4 p)) g (zeroIf4 cfg p b g)).fragments code) :
    ∃ r, ipv4Meaning (reassembledEcn4 z.header n code ++ out) = some r ∧
      Ipv4WithinTimeout cfg.timeout4 (timed (received s hist p)) ∧
      Ipv4Reassembly ((timed (received s hist p)).map Prod.snd) r := by
  obtain ⟨held, times, alive⟩ := held_arriving valid inv fresh b ok clean fragmented shape
  obtain ⟨r, meaning, sound⟩ := held_sound held done
    (Nat.le_trans sized (Nat.min_le_right _ _)) reassembled ecn
  exact ⟨r, meaning, held_within held cfg.timeout4 s.now times alive, by
    rw [timed_snd]; exact sound⟩

#print axioms transition_held
#print axioms run_held
#print axioms meaning_rebuilt
#print axioms held_sound
#print axioms reassembly_sound

/-! ## Delivery: a complete datagram that fits is delivered

RFC 1122 3.3.2: "EMTU_R MUST be greater than or equal to 576". RFC 791 3.1:
"All hosts must be prepared to accept datagrams of up to 576 octets (whether
they arrive whole or in fragments)". -/

/-- Data can always be chosen for a complete set of pieces. -/
theorem reassembles_exists {fragments : List Fragment} {last : Option Nat} {n : Nat}
    (complete : Complete fragments last) (known : last = some n) :
    ∃ out, Reassembles fragments n out := by
  obtain ⟨n', eq, covered⟩ := complete
  have same : n' = n := Option.some.inj (eq.symm.trans known)
  subst same
  have build : ∀ m, m ≤ n' → ∃ out : List UInt8, out.length = m ∧
      ∀ (i : Nat) (byte : UInt8), out[i]? = some byte →
        ∃ f ∈ fragments, f.byteAt i = some byte := by
    intro m
    induction m with
    | zero => intro _; exact ⟨[], rfl, fun i byte h => by simp at h⟩
    | succ m ih =>
      intro le
      obtain ⟨out, len, each⟩ := ih (by omega)
      obtain ⟨f, among, from', to'⟩ := covered m (by omega)
      have finish : f.finish = f.start + f.bytes.length := rfl
      have valid : m - f.start < f.bytes.length := by omega
      refine ⟨out ++ [f.bytes[m - f.start]], by simp [len], ?_⟩
      intro i byte h
      by_cases old : i < out.length
      · rw [List.getElem?_append_left old] at h
        exact each i byte h
      · obtain ⟨within, value⟩ := List.getElem?_eq_some_iff.mp h
        have at' : i = m := by
          simp only [List.length_append, List.length_singleton] at within
          omega
        subst at'
        refine ⟨f, among, ?_⟩
        have picked : (out ++ [f.bytes[i - f.start]])[i]? = some f.bytes[i - f.start] := by
          rw [List.getElem?_append_right (by omega)]
          simp [len]
        rw [picked] at h
        unfold Fragment.byteAt
        simp only [from', ite_true]
        rw [← Option.some.inj h]
        exact List.getElem?_eq_getElem valid
  obtain ⟨out, len, each⟩ := build n' (Nat.le_refl _)
  exact ⟨out, len, each⟩

theorem specDest_exists (cfg : Config) (destination : List UInt8) :
    ∃ spec, SpecDest cfg false destination spec := by
  classical
  unfold SpecDest
  by_cases group : (broadcastTo4 cfg destination || multicast4 destination) = true
  · by_cases own : ∃ a, cfg.local4 a = true
    · obtain ⟨a, mine⟩ := own
      refine ⟨some a, ?_⟩
      simp only [Bool.false_eq_true, ite_false, group, ite_true]
      exact ⟨fun a' same => (by cases same; exact mine), fun absent => (by cases absent)⟩
    · refine ⟨none, ?_⟩
      simp only [Bool.false_eq_true, ite_false, group, ite_true]
      refine ⟨fun a' same => (by cases same), fun _ a => ?_⟩
      cases value : cfg.local4 a with
      | false => rfl
      | true => exact absurd ⟨a, value⟩ own
  · exact ⟨some destination, by simp [group]⟩

/-- Every reassembled or whole datagram has somewhere to go: IPsec, ICMP, a
transport, or the Protocol Unreachable path. -/
theorem dispatch4_total (cfg : Config) (h payload : List UInt8) (fragmented reportable : Bool)
    (invoking : List UInt8) (s : Machine) :
    ∃ s', Dispatch4 cfg h payload fragmented reportable invoking s s' := by
  classical
  obtain ⟨spec, specific⟩ := specDest_exists cfg (destination4 h)
  by_cases security : v4Protocol h = 50 ∨ v4Protocol h = 51
  · exact ⟨_, .ipsec s spec security specific⟩
  · by_cases icmp : v4Protocol h = 1
    · by_cases valid : ValidIcmp (control4 (stampHeader4 s.now spec h) payload fragmented spec)
      · exact ⟨_, .icmp s spec icmp specific valid⟩
      · exact ⟨_, .icmpBad s spec icmp specific valid⟩
    · have other : v4Protocol h ≠ 1 ∧ v4Protocol h ≠ 50 ∧ v4Protocol h ≠ 51 :=
        ⟨icmp, fun esp => security (Or.inl esp), fun ah => security (Or.inr ah)⟩
      cases known : cfg.upper4 (v4Protocol h) with
      | true => exact ⟨_, .upper s spec other known specific⟩
      | false => exact ⟨_, .unknown s other known⟩

/-- The end the engine computes is no earlier than the end of the fragment
that completes the datagram, when that fragment agrees with what is held. -/
theorem finish_le {now : Nat} {old : Option Reassembly} {g : Fragment} {zero : Option Zero}
    {n : Nat} {z : Zero} (done : Finished (accumulate now old g zero) n z)
    (consistent : ∀ r, old = some r → EndFits r.fragments r.last g) : g.finish ≤ n := by
  obtain ⟨last, _, _⟩ := done
  cases old with
  | none =>
      simp only [accumulate, FinalEnd] at last
      split at last
      · cases last
      · exact Nat.le_of_eq (Option.some.inj last)
  | some r =>
      simp only [accumulate, FinalEnd] at last
      split at last
      · exact ((consistent r rfl).1 n last).1
      · exact Nat.le_of_eq (Option.some.inj last)

/-- When the arriving fragment completes a datagram that fits and whose ECN
codepoints may be combined, and the fragment is not one `Irregular4` lets the
engine drop, every result the engine relation allows is delivery of the
reassembled datagram. -/
theorem complete_delivered {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    {n : Nat} {z : Zero} (h : Receive4 cfg s p b s') (ok : WellFormed4 p)
    (addressed : Addressed4 cfg p b) (clean : Clean4 p)
    (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
    (regular : ¬ Irregular4 cfg s p) (room : Available cfg s (key4 p))
    (done : Finished (accumulate s.now (s.lookup (key4 p)) (piece4 p)
      (zeroIf4 cfg p b (piece4 p))) n z)
    (sized : z.header.length + n ≤ limit4 cfg)
    (compatible : ∃ code, ReassemblyEcn (accumulate s.now (s.lookup (key4 p)) (piece4 p)
      (zeroIf4 cfg p b (piece4 p))).fragments code) :
    ∃ out code,
      Reassembles (accumulate s.now (s.lookup (key4 p)) (piece4 p)
        (zeroIf4 cfg p b (piece4 p))).fragments n out ∧
      ReassemblyEcn (accumulate s.now (s.lookup (key4 p)) (piece4 p)
        (zeroIf4 cfg p b (piece4 p))).fragments code ∧
      Dispatch4 cfg (reassembledEcn4 z.header n code) out true z.reportable z.invoking
        (s.put (key4 p) none) s' := by
  classical
  have aligned : Aligned (piece4 p) :=
    Classical.byContradiction fun odd => regular (Or.inl odd)
  have entire : ∀ g, Shaped4 (piece4 p) g → g = piece4 p :=
    fun g shaped => shaped.elim id (fun cut => absurd aligned cut.1)
  cases h with
  | malformed => exact absurd ok ‹¬ WellFormed4 p›
  | misaddressed => exact absurd addressed ‹¬ Addressed4 cfg p b›
  | badOption =>
      have fault := ‹optionsFault4 p = some _›
      rw [clean.1] at fault; cases fault
  | sourceRouteFailed =>
      have unfinished := ‹routeOpen4 p = true›
      rw [clean.2] at unfinished; cases unfinished
  | whole => exact absurd ‹v4MF p = false ∧ v4FragmentOffset p = 0› fragmented
  | full =>
      have absent := ‹s.lookup (key4 p) = none›
      have occupied := ‹cfg.slots ≤ s.slots.length›
      rcases room with present | free
      · exact absurd absent present
      · omega
  | irregularDrop => exact absurd ‹Irregular4 cfg s p› regular
  | irregularAbandon => exact absurd ‹Irregular4 cfg s p› regular
  | keep =>
      have same := entire _ ‹Shaped4 (piece4 p) _›
      subst same
      have incomplete := ‹∀ n z, ¬ Finished _ n z›
      exact absurd done (incomplete n z)
  | ecnConflict =>
      have same := entire _ ‹Shaped4 (piece4 p) _›
      subst same
      have conflict := ‹∀ code, ¬ ReassemblyEcn _ code›
      obtain ⟨code, combined⟩ := compatible
      exact absurd combined (conflict code)
  | finish =>
      have same := entire _ ‹Shaped4 (piece4 p) _›
      subst same
      have done' := ‹Finished _ _ _›
      have sameEnd := Option.some.inj (done'.1.symm.trans done.1)
      have sameZero := Option.some.inj (done'.2.2.symm.trans done.2.2)
      subst sameEnd sameZero
      exact ⟨_, _, ‹Reassembles _ _ _›, ‹ReassemblyEcn _ _›, ‹Dispatch4 _ _ _ _ _ _ _ _›⟩
  | finishOversize =>
      have same := entire _ ‹Shaped4 (piece4 p) _›
      subst same
      have done' := ‹Finished _ _ _›
      have sameEnd := Option.some.inj (done'.1.symm.trans done.1)
      have sameZero := Option.some.inj (done'.2.2.symm.trans done.2.2)
      subst sameEnd sameZero
      have oversize := ‹limit4 cfg < _›
      omega

/-- RFC 791 3.1 and RFC 1122 3.3.2, the delivery direction of
`Ipv4ReassemblyContract.delivers_576`, for the engine. In a state where `Inv`
holds, let an aligned fragment arrive that agrees with the end already known,
with a slot available, and let it complete a datagram of at most 576 octets
whose fragments do not mix CE with Not-ECT. Then the engine can take the
fragment, and whatever it does with it, it delivers the reassembled datagram:
it dispatches octets whose meaning is an `Ipv4Reassembly` of the fragments
received for the key, all within the timeout. The size never stops it. -/
theorem delivers_576 {cfg : Config} (valid : cfg.Valid) {s : Machine}
    {hist : Key → List (Nat × List UInt8)} (inv : Inv s hist) (fresh : Fresh cfg s)
    {p : List UInt8} (b : LinkCast) {n : Nat} {z : Zero} (ok : WellFormed4 p)
    (addressed : Addressed4 cfg p b) (clean : Clean4 p)
    (fragmented : ¬ (v4MF p = false ∧ v4FragmentOffset p = 0))
    (aligned : Aligned (piece4 p))
    (consistent : ∀ r, s.lookup (key4 p) = some r → EndFits r.fragments r.last (piece4 p))
    (room : Available cfg s (key4 p))
    (done : Finished (accumulate s.now (s.lookup (key4 p)) (piece4 p)
      (zeroIf4 cfg p b (piece4 p))) n z)
    (small : z.header.length + n ≤ 576)
    (compatible : ¬ (0 ∈ (accumulate s.now (s.lookup (key4 p)) (piece4 p)
        (zeroIf4 cfg p b (piece4 p))).fragments.map Fragment.ecn ∧
      3 ∈ (accumulate s.now (s.lookup (key4 p)) (piece4 p)
        (zeroIf4 cfg p b (piece4 p))).fragments.map Fragment.ecn)) :
    (∃ s', Receive4 cfg s p b s') ∧
    ∀ s', Receive4 cfg s p b s' → ∃ out code r,
      Dispatch4 cfg (reassembledEcn4 z.header n code) out true z.reportable z.invoking
        (s.put (key4 p) none) s' ∧
      ipv4Meaning (reassembledEcn4 z.header n code ++ out) = some r ∧
      Ipv4WithinTimeout cfg.timeout4 (timed (received s hist p)) ∧
      Ipv4Reassembly ((timed (received s hist p)).map Prod.snd) r := by
  have shape : Shaped4 (piece4 p) (piece4 p) := Or.inl rfl
  obtain ⟨held, times, alive⟩ := held_arriving valid inv fresh b ok clean fragmented shape
  have minimum := valid.emtu4.1
  have sized : z.header.length + n ≤ limit4 cfg := by unfold limit4; omega
  have headerLen : 20 ≤ z.header.length := by
    obtain ⟨tp, among, _, eq, _⟩ := held.zero z done.2.2
    obtain ⟨⟨len, _, ihl, total, fits, _⟩, _⟩ := held.packets tp among
    rw [eq]
    simp only [header4, List.length_take]; omega
  have ends := finish_le done consistent
  have fits : 20 + (piece4 p).finish ≤ limit4 cfg := by omega
  have regular : ¬ Irregular4 cfg s p := by
    rintro (odd | big | ⟨r, found, bad⟩)
    · exact odd aligned
    · omega
    · exact bad (consistent r found)
  have codes : ∀ f ∈ (accumulate s.now (s.lookup (key4 p)) (piece4 p)
      (zeroIf4 cfg p b (piece4 p))).fragments, f.ecn < 4 := by
    intro f among
    obtain ⟨tp, _, shaped⟩ := held.pieces f among
    rw [(shaped_facts shaped).2.2.1]
    show byteAt tp.2 1 % 4 < 4
    omega
  have available := reassemblyEcn_available _ codes compatible
  constructor
  · obtain ⟨code, ecn⟩ := available
    obtain ⟨out, reassembled⟩ := reassembles_exists done.2.1 done.1
    obtain ⟨s', dispatch⟩ := dispatch4_total cfg (reassembledEcn4 z.header n code) out true
      z.reportable z.invoking (s.put (key4 p) none)
    exact ⟨s', Receive4.finish s s' p b (piece4 p) n z out code ok addressed clean fragmented
      shape fits room consistent done sized reassembled ecn dispatch⟩
  · intro s' step
    obtain ⟨out, code, reassembled, ecn, dispatch⟩ :=
      complete_delivered step ok addressed clean fragmented regular room done sized available
    obtain ⟨r, meaning, within, sound⟩ :=
      reassembly_sound valid inv fresh b ok clean fragmented shape done sized reassembled ecn
    exact ⟨out, code, r, dispatch, meaning, within, sound⟩

#print axioms complete_delivered
#print axioms delivers_576
#print axioms zero_invoking

end IpSpec.Reassembly4
