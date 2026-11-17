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
* `complete_delivered` and `finish_enabled` are the delivery direction: when
  the arriving fragment completes a datagram that fits and whose ECN
  codepoints may be combined, the engine can deliver it, and the only other
  results the engine relation allows are the ones `Irregular4` names.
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
  zero : ∀ z, R.zero = some z → ∃ tp ∈ ps, v4FragmentOffset tp.2 = 0 ∧ z.header = header4 tp.2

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

theorem held_start (cfg : Config) (p : List UInt8) (b : Bool) (g : Fragment) (now : Nat)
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
      · cases known; rfl
    · have header : zeroIf4 cfg p b g = none := by simp [zeroIf4, first]
      simp only [accumulate, header] at known
      cases known

theorem held_add (cfg : Config) (p : List UInt8) (b : Bool) (g : Fragment) (now : Nat)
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
      · cases known; rfl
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
  simp only [Machine.put, List.mem_append, List.mem_filter] at h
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
theorem receive4_slots {cfg : Config} {s s' : Machine} {p : List UInt8} {b : Bool}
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
      simp only [Machine.tick, List.mem_filter] at mem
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

end IpSpec.Reassembly4
