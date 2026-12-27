import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.Host.Log.WireCloseOrigin

/-! # `ToListenOk` across a host step

`ToListenOk` reads each record's connection logs alone: every log that ends
toward LISTEN is followed by one that starts in LISTEN (`ListenNext`). A step
keeps it when every other record keeps its logs and the record it changes
still has `ListenNext`; the lemmas below give that for the usual changes of a
record's last log. -/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace TcpLayerTopFrameToListen

variable {Message : Type}

/-- `ToListenOk` read on one record's logs. -/
def ListenNext (xs : List (Inc Message)) : Prop :=
  ∀ idx c, xs[idx]? = some c → ended c.proto = true → nextStart c.toConn = .listen →
    ∃ d, xs[idx + 1]? = some d ∧ d.start = .listen

theorem toListenOk_iff {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} :
    ToListenOk log cs ↔ ∀ nm ∈ names log, ListenNext (cs nm) := Iff.rfl

theorem listenNext_of_toListenOk {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (h : ToListenOk log cs) {nm : Nat} (hnm : nm ∈ names log) : ListenNext (cs nm) :=
  h nm hnm

/-- The frame: names only grow by `nm`, every other record keeps its logs, and
record `nm` keeps `ListenNext`. -/
theorem toListenOk_frame {L L' : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (h : ToListenOk L cs) {nm : Nat}
    (hnames : ∀ n ∈ names L', n ≠ nm → n ∈ names L)
    (hother : ∀ n, n ≠ nm → cs' n = cs n)
    (hnm : ListenNext (cs' nm)) : ToListenOk L' cs' := by
  intro n hn
  by_cases he : n = nm
  · subst he; exact hnm
  · rw [hother n he]; exact h n (hnames n hn he)

/-- Every record keeps its logs and names only grow by records with no logs
ending toward LISTEN unfollowed. -/
theorem toListenOk_same {L L' : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (h : ToListenOk L cs) (hnames : ∀ n ∈ names L', n ∈ names L)
    (hcs : ∀ n ∈ names L', cs' n = cs n) : ToListenOk L' cs' := by
  intro n hn
  rw [hcs n hn]; exact h n (hnames n hn)

/-- A single log that does not end toward LISTEN. -/
theorem listenNext_single {c : Inc Message}
    (hc : ended c.proto = true → nextStart c.toConn ≠ .listen) : ListenNext [c] := by
  intro idx d hget hend hns
  cases idx with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact absurd hns (hc hend)
  | succ k => simp at hget

/-- `ListenNext` of `pre ++ rest` from that of `pre ++ [c]` when `rest` starts
with a log that starts as `c` did and `rest` has `ListenNext` itself. -/
theorem listenNext_replace_last {pre rest : List (Inc Message)} {c c' : Inc Message}
    (h : ListenNext (pre ++ [c])) (hstart : c'.start = c.start)
    (hrest : ListenNext (c' :: rest)) : ListenNext (pre ++ c' :: rest) := by
  intro idx d hget hend hns
  by_cases hlt : idx < pre.length
  · have hold : (pre ++ [c])[idx]? = some d := by
      rw [List.getElem?_append_left hlt]; rwa [List.getElem?_append_left hlt] at hget
    obtain ⟨e, he, hes⟩ := h idx d hold hend hns
    by_cases hlt1 : idx + 1 < pre.length
    · refine ⟨e, ?_, hes⟩
      rw [List.getElem?_append_left hlt1]; rwa [List.getElem?_append_left hlt1] at he
    · have heq : idx + 1 = pre.length := by omega
      rw [heq, List.getElem?_append_right (le_refl _), Nat.sub_self] at he
      simp only [List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      refine ⟨c', ?_, by rw [hstart]; exact hes⟩
      rw [heq, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  · have hge : pre.length ≤ idx := by omega
    rw [List.getElem?_append_right hge] at hget
    obtain ⟨e, he, hes⟩ := hrest (idx - pre.length) d hget hend hns
    refine ⟨e, ?_, hes⟩
    rw [List.getElem?_append_right (by omega)]
    rw [show idx + 1 - pre.length = idx - pre.length + 1 by omega]; exact he

/-- The last log changed to one that starts as it did and does not end toward
LISTEN. -/
theorem listenNext_snoc {pre : List (Inc Message)} {c c' : Inc Message}
    (h : ListenNext (pre ++ [c])) (hstart : c'.start = c.start)
    (hc' : ended c'.proto = true → nextStart c'.toConn ≠ .listen) : ListenNext (pre ++ [c']) :=
  listenNext_replace_last h hstart (listenNext_single hc')

/-- Where the log after `c` starts follows its final protocol event. -/
theorem nextStart_congr {c c' : Inc Message} (hproto : c'.proto = c.proto)
    (_sameStart : c'.start = c.start) : nextStart c'.toConn = nextStart c.toConn := by
  unfold nextStart; rw [hproto]

/-- A log with the start and protocol events of one that does not end toward
LISTEN does not either. -/
theorem not_toListen_congr {c c' : Inc Message} (hproto : c'.proto = c.proto)
    (hstart : c'.start = c.start) (h : ended c.proto = true → nextStart c.toConn ≠ .listen) :
    ended c'.proto = true → nextStart c'.toConn ≠ .listen := by
  rw [hproto, nextStart_congr hproto hstart]; exact h

/-- The last log of a record with `ListenNext` does not end toward LISTEN:
no log follows it. -/
theorem listenNext_last {pre : List (Inc Message)} {c : Inc Message}
    (h : ListenNext (pre ++ [c])) : ended c.proto = true → nextStart c.toConn ≠ .listen := by
  intro hend hns
  obtain ⟨d, hd, -⟩ := h pre.length c
    (by rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl) hend hns
  rw [List.getElem?_eq_none (by simp)] at hd
  cases hd

/-- The last log changed to one with the same start and protocol events (an
event that is no protocol event appended to it). -/
theorem listenNext_snoc_same {pre : List (Inc Message)} {c c' : Inc Message}
    (h : ListenNext (pre ++ [c])) (hproto : c'.proto = c.proto)
    (hstart : c'.start = c.start) : ListenNext (pre ++ [c']) := by
  have hns := nextStart_congr hproto hstart
  refine listenNext_snoc h hstart (fun he hl => listenNext_last h ?_ (by rw [← hns]; exact hl))
  rw [← hproto]; exact he

/-- A log `c` followed by a log `d` that starts in LISTEN (when `c` ends toward
it) and does not end toward LISTEN. -/
theorem listenNext_pair {c d : Inc Message}
    (hc : ended c.proto = true → nextStart c.toConn = .listen → d.start = .listen)
    (hd : ended d.proto = true → nextStart d.toConn ≠ .listen) : ListenNext [c, d] := by
  intro idx e hget hend hns
  match idx with
  | 0 =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact ⟨d, rfl, hc hend hns⟩
  | 1 =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact absurd hns (hd hend)
  | k + 2 => simp at hget

/-- The last log changed to `c'` (starting as it did) and followed by `d`. -/
theorem listenNext_snoc_pair {pre : List (Inc Message)} {c c' d : Inc Message}
    (h : ListenNext (pre ++ [c])) (hstart : c'.start = c.start)
    (hc' : ended c'.proto = true → nextStart c'.toConn = .listen → d.start = .listen)
    (hd : ended d.proto = true → nextStart d.toConn ≠ .listen) :
    ListenNext (pre ++ [c', d]) :=
  listenNext_replace_last h hstart (listenNext_pair hc' hd)

/-- A log `d` appended after the logs `xs`, whose last log does not end toward
LISTEN or `d` starts in LISTEN. -/
theorem listenNext_append {xs : List (Inc Message)} {d : Inc Message} (h : ListenNext xs)
    (hlast : ∀ c, xs.getLast? = some c → ended c.proto = true →
      nextStart c.toConn = .listen → d.start = .listen)
    (hd : ended d.proto = true → nextStart d.toConn ≠ .listen) : ListenNext (xs ++ [d]) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨pre, c, rfl⟩
  · exact listenNext_single hd
  · rw [List.concat_eq_append] at h hlast ⊢
    rw [List.append_assoc, List.singleton_append]
    exact listenNext_replace_last h rfl
      (listenNext_pair (hlast c (by simp)) hd)

/-! ## Names of an extended log -/

theorem mem_names_append {L M : List (HostEv Message)} {n : Nat} :
    n ∈ names (L ++ M) ↔ n ∈ names L ∨ n ∈ names M := by
  induction L with
  | nil => simp [names]
  | cons e rest ih => cases e <;> simp [names, ih, or_assoc]

theorem names_map_conn_eq {nm : Nat} {xs : List (Tagged Message)} {n : Nat}
    (h : n ∈ names (xs.map (HostEv.conn nm))) : n = nm := by
  induction xs with
  | nil => simp [names] at h
  | cons x xs ih =>
    simp only [List.map_cons, names, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact ih h

/-- Names after appending events of record `nm` only. -/
theorem names_append_conns {L : List (HostEv Message)} {nm : Nat} (xs : List (Tagged Message)) :
    ∀ n ∈ names (L ++ xs.map (HostEv.conn nm)), n ≠ nm → n ∈ names L := by
  intro n hn hne
  rcases mem_names_append.mp hn with h | h
  · exact h
  · exact absurd (names_map_conn_eq h) hne

/-- Record `nm`'s events `xs` appended: every other record keeps its logs and
record `nm` keeps `ListenNext`. -/
theorem toListenOk_append_conns {L : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (h : ToListenOk L cs) {nm : Nat} (xs : List (Tagged Message))
    (hother : ∀ n, n ≠ nm → cs' n = cs n) (hnm : ListenNext (cs' nm)) :
    ToListenOk (L ++ xs.map (HostEv.conn nm)) cs' :=
  toListenOk_frame h (names_append_conns xs) hother hnm

/-- One event of record `nm` appended. -/
theorem toListenOk_snoc_conn {L : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (h : ToListenOk L cs) {nm : Nat} (x : Tagged Message)
    (hother : ∀ n, n ≠ nm → cs' n = cs n) (hnm : ListenNext (cs' nm)) :
    ToListenOk (L ++ [HostEv.conn nm x]) cs' :=
  toListenOk_append_conns h [x] hother hnm

/-- Events of no record appended (segments in CLOSED or LISTEN, ignored,
discarded or refused ones), every record keeping its logs. -/
theorem toListenOk_append_other {L M : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (h : ToListenOk L cs) (hM : names M = [])
    (hcs : ∀ n ∈ names L, cs' n = cs n) : ToListenOk (L ++ M) cs' := by
  have hn : ∀ n ∈ names (L ++ M), n ∈ names L := fun n hn => by
    rcases mem_names_append.mp hn with h' | h'
    · exact h'
    · rw [hM] at h'; cases h'
  exact toListenOk_same h hn (fun n h' => hcs n (hn n h'))

/-- `ListenNext` of a record whose logs are `pre ++ [c]`. -/
theorem listenNext_of_last {log : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (h : ToListenOk log cs) {nm : Nat} (hnm : nm ∈ names log) {pre : List (Inc Message)}
    {c : Inc Message} (hcs : cs nm = pre ++ [c]) : ListenNext (pre ++ [c]) :=
  hcs ▸ h nm hnm

/-- No TIME-WAIT hand-off close sits unmatched at the end of a host log. -/
def HandOffsComplete (log : List (HostEv Message)) : Prop :=
  ∀ i nm x t, log[i]? = some (.conn nm x) → x.ev = .entry (.wire (.closed t .handOff)) →
    i + 1 < log.length

theorem handOffsComplete_nil : HandOffsComplete ([] : List (HostEv Message)) := by
  intro _ _ _ _ hi; simp at hi

theorem handOffsComplete_append {L M : List (HostEv Message)}
    (hL : HandOffsComplete L) (hM : HandOffsComplete M) : HandOffsComplete (L ++ M) := by
  intro i nm x t hi hev
  by_cases hlt : i < L.length
  · rw [List.getElem?_append_left hlt] at hi
    exact Nat.lt_of_lt_of_le (hL i nm x t hi hev) (by simp)
  · have hge : L.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    have suffixBound := hM (i - L.length) nm x t hi hev
    rw [List.length_append]
    omega

theorem handOffsComplete_append_safe {L M : List (HostEv Message)}
    (hL : HandOffsComplete L)
    (hM : ∀ nm x t, HostEv.conn nm x ∈ M → x.ev ≠ .entry (.wire (.closed t .handOff))) :
    HandOffsComplete (L ++ M) :=
  handOffsComplete_append hL (fun _ nm x t got closes =>
    (hM nm x t (List.mem_of_getElem? got) closes).elim)

/-- The accepted SYN completes the preceding donor close. -/
theorem handOffsComplete_append_pair {L : List (HostEv Message)}
    (complete : HandOffsComplete L) (donor recipient : Nat) (close accept : Tagged Message)
    (rx : Rx) (more : RecvMore) (receives : accept.ev = .entry (.received rx more)) :
    HandOffsComplete (L ++ [.conn donor close, .conn recipient accept]) := by
  apply handOffsComplete_append complete
  intro i nm x t got closes
  have bound := (List.getElem?_eq_some_iff.mp got).1
  simp only [List.length_cons, List.length_nil] at bound ⊢
  by_cases first : i = 0
  · omega
  · have second : i = 1 := by omega
    subst i
    have same : x = accept := (HostEv.conn.inj (Option.some.inj got)).2.symm
    subst x
    rw [receives] at closes
    cases closes

theorem handOffsComplete_snoc_nonConn {L : List (HostEv Message)} {e : HostEv Message}
    (hL : HandOffsComplete L) (hne : ∀ nm x, e ≠ .conn nm x) :
    HandOffsComplete (L ++ [e]) :=
  handOffsComplete_append_safe hL (fun nm x _ hmem =>
    absurd (List.mem_singleton.mp hmem).symm (hne nm x))

theorem handOffsComplete_snoc_conn_ne {L : List (HostEv Message)} {nm : Nat} {x : Tagged Message}
    (hL : HandOffsComplete L) (hno : ∀ t, x.ev ≠ .entry (.wire (.closed t .handOff))) :
    HandOffsComplete (L ++ [.conn nm x]) :=
  handOffsComplete_append_safe hL (fun _ _ t hmem => by
    obtain rfl := HostEv.conn.inj (List.mem_singleton.mp hmem) |>.2
    exact hno t)

theorem handOffRecipient_in_prefix {L M : List (HostEv Message)}
    (complete : HandOffsComplete L)
    (ordinary : ∀ nm x t, HostEv.conn nm x ∈ M → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (i donor : Nat) (close : Tagged Message) (t : Nat)
    (atClose : (L ++ M)[i]? = some (.conn donor close))
    (closes : close.ev = .entry (.wire (.closed t .handOff))) : i + 1 < L.length := by
  have before : i < L.length := by
    by_contra outside
    rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at atClose
    exact ordinary donor close t (List.mem_of_getElem? atClose) closes
  rw [List.getElem?_append_left before] at atClose
  exact complete i donor close t atClose closes

theorem handOffsOk_append_non_handoff {L M : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (hho : HandOffsOk L cs)
    (oldSuccessor : ∀ i n tag t, L[i]? = some (.conn n tag) →
      tag.ev = .entry (.wire (.closed t .handOff)) → i + 1 < (L ++ M).length → i + 1 < L.length)
    (hM : ∀ nm x t, HostEv.conn nm x ∈ M → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (hcur : ∀ i nm0 x0 t c evs, i < L.length → L[i]? = some (.conn nm0 x0) →
      x0.ev = .entry (.wire (.closed t .handOff)) →
      current (cs nm0) (subLog nm0 (L.take i)).length = some (c, evs) →
      ∃ c' evs', current (cs' nm0) (subLog nm0 (L.take i)).length = some (c', evs') ∧
        c'.pair = c.pair ∧ c'.agreed = c.agreed ∧ entries evs' = entries evs)
    (hheld : ∀ i < L.length, held cs' (L.take i) = held cs (L.take i))
    (hiss : ∀ i nm0 x0 t nm' y r m c evs, i + 1 < L.length →
      L[i]? = some (.conn nm0 x0) → x0.ev = .entry (.wire (.closed t .handOff)) →
      current (cs nm0) (subLog nm0 (L.take i)).length = some (c, evs) →
      L[i + 1]? = some (.conn nm' y) → y.ev = .entry (.received r m) →
      ∀ c', incAt (cs' nm') (subLog nm' (L.take (i + 1))).length = some c' →
        ∀ iss, (sndState c'.agreed c'.proto).iss = some iss →
          ReopenIsnOk c.agreed (proj (entries evs)) iss) :
    HandOffsOk (L ++ M) cs' := by
  intro i nm0 x0 t hi hev
  by_cases hlt : i < L.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨c, evs, hcur0, hlis0, hrest0⟩ := hho i nm0 x0 t hi hev
    obtain ⟨c', evs', hcur', hpair', hag', hevs'⟩ := hcur i nm0 x0 t c evs hlt hi hev hcur0
    refine ⟨c', evs', ?_, ?_, ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact hcur'
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt), hheld i hlt]
      obtain ⟨l, hl, hltak⟩ := hlis0
      exact ⟨l, hl, by rwa [hpair']⟩
    · intro successor
      have hi1 := oldSuccessor i nm0 x0 t hi hev successor
      obtain ⟨nm', y, r, m, hne', hnext0, hyev, hypair, hrt, htw, _⟩ := hrest0 hi1
      refine ⟨nm', y, r, m, hne', ?_, hyev, by rwa [hpair'], hrt, ?_, ?_⟩
      · rw [List.getElem?_append_left hi1]; exact hnext0
      · rw [hag', show proj (entries evs') = proj (entries evs) by rw [hevs']]; exact htw
      · intro c1 hinc1 iss hiss1
        rw [List.take_append_of_le_length (Nat.le_of_lt hi1)] at hinc1
        rw [hag', show proj (entries evs') = proj (entries evs) by rw [hevs']]
        exact hiss i nm0 x0 t nm' y r m c evs hi1 hi hev hcur0 hnext0 hyev c1 hinc1 iss hiss1
  · have hge : L.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    exact absurd hev (hM nm0 x0 t (List.mem_of_getElem? hi))

/-- The donor history and every completed pair are valid on a host prefix. -/
theorem handOffsOk_prefix {L suffix : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (handoffs : HandOffsOk (L ++ suffix) cs) : HandOffsOk L cs := by
  intro i donor tag t got closes
  have before := (List.getElem?_eq_some_iff.mp got).1
  obtain ⟨previous, history, reading, listening, rest⟩ :=
    handoffs i donor tag t ((List.getElem?_append_left before).trans got) closes
  rw [List.take_append_of_le_length (Nat.le_of_lt before)] at reading listening
  refine ⟨previous, history, reading, listening, fun next => ?_⟩
  obtain ⟨recipient, received, rx, more, distinct, atRx, event, pair, time, eligible, iss⟩ :=
    rest (by simp only [List.length_append]; omega)
  rw [List.getElem?_append_left next] at atRx
  rw [List.take_append_of_le_length (Nat.le_of_lt next)] at iss
  exact ⟨recipient, received, rx, more, distinct, atRx, event, pair, time, eligible, iss⟩

/-- A partial host history may stop at its donor close. The listener must
already be available at that prefix. -/
theorem handOffsOk_append_snoc {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor : Nat} {tag : Tagged Message} {c : Inc Message} {history : List (Ev Message)}
    (before : HandOffsOk L cs) (complete : HandOffsComplete L)
    (donorRead : current (cs donor) (subLog donor L).length = some (c, history))
    (awaits : ∀ t, tag.ev = .entry (.wire (.closed t .handOff)) →
      ∃ listener ∈ (held cs L).listening, listener.takes c.pair) :
    HandOffsOk (L ++ [.conn donor tag]) cs := by
  intro i nm x t got closes
  by_cases old : i < L.length
  · rw [List.getElem?_append_left old] at got
    have paired := complete i nm x t got closes
    obtain ⟨previous, history, reading, listener, next⟩ := before i nm x t got closes
    rw [List.take_append_of_le_length (Nat.le_of_lt old)]
    refine ⟨previous, history, reading, listener, fun _ => ?_⟩
    obtain ⟨recipient, tag, rx, more, distinct, received, event, pair, time, eligible, iss⟩ := next paired
    rw [List.getElem?_append_left paired, List.take_append_of_le_length (Nat.le_of_lt paired)]
    exact ⟨recipient, tag, rx, more, distinct, received, event, pair, time, eligible, iss⟩
  · have bound := (List.getElem?_eq_some_iff.mp got).1
    have index : i = L.length := by simp only [List.length_append, List.length_singleton] at bound; omega
    subst i
    rw [List.getElem?_append_right (Nat.le_refl _)] at got
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, HostEv.conn.injEq] at got
    obtain ⟨rfl, rfl⟩ := got
    rw [List.take_left]
    exact ⟨c, history, donorRead, awaits t closes, fun more => by simp at more⟩

/-- The two new events extend the already checked handoffs in the old prefix.
The selected listener supplies the held-listener witness, and the recipient
ISS is checked against the exact donor history. -/
theorem handOffsOk_append_pair {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    {donor listener prior : Nat} {close receive : Tagged Message} {c : Inc Message}
    (before : HandOffsOk L cs) (complete : HandOffsComplete L)
    (receipt : HostHandoffAtOffset (L ++ [.conn donor close, .conn listener receive]) cs listener prior c)
    (atBoundary : receipt.index = L.length)
    (floor : ∀ next, incAt (cs listener) (prior + receipt.ownIndex) = some next →
      ∀ iss, (sndState next.agreed next.proto).iss = some iss →
        ReopenIsnOk receipt.previous.agreed (proj (entries receipt.previousLog)) iss) :
    HandOffsOk (L ++ [.conn donor close, .conn listener receive]) cs := by
  intro i nm event t got closes
  by_cases old : i < L.length
  · rw [List.getElem?_append_left old] at got
    have paired := complete i nm event t got closes
    obtain ⟨previous, history, reading, listening, next⟩ := before i nm event t got closes
    rw [List.take_append_of_le_length (Nat.le_of_lt old)]
    refine ⟨previous, history, reading, listening, fun _ => ?_⟩
    obtain ⟨recipient, tag, rx, more, distinct, received, event, pair, time, eligible, iss⟩ := next paired
    rw [List.getElem?_append_left paired, List.take_append_of_le_length (Nat.le_of_lt paired)]
    exact ⟨recipient, tag, rx, more, distinct, received, event, pair, time, eligible, iss⟩
  · have indexBound := (List.getElem?_eq_some_iff.mp got).1
    have last : i < L.length + 2 := by simpa using indexBound
    rw [← atBoundary] at old last
    have readPair := receipt.atRecipient
    by_cases first : i = receipt.index
    · subst i
      obtain ⟨sameName, sameEvent⟩ := HostEv.conn.inj (Option.some.inj (receipt.atClose.symm.trans got))
      subst nm
      subst event
      have sameTime : receipt.time = t := Event.closed.inj
        (Entry.wire.inj (Ev.entry.inj (receipt.closes.symm.trans closes))) |>.1
      subst t
      refine ⟨receipt.previous, receipt.previousLog, receipt.previousCurrent, ?_, fun _ => ?_⟩
      · have member := firstMatchingListener_mem receipt.selects
        obtain ⟨named, matching⟩ := List.mem_filter.mp member
        obtain ⟨bound, boundMember, takes⟩ := List.any_eq_true.mp matching
        exact ⟨bound, List.mem_flatMap.mpr ⟨listener, List.mem_eraseDups.mp named, boundMember⟩, of_decide_eq_true takes⟩
      · refine ⟨listener, receipt.recipient, receipt.syn, receipt.more, receipt.different.symm,
          readPair, receipt.receives, receipt.recipientPair, receipt.sameTime, receipt.eligible, ?_⟩
        intro next atNext iss readIss
        rw [receipt.offset] at atNext
        exact floor next atNext iss readIss
    · have second : i = receipt.index + 1 := by omega
      subst i
      have eq : event = receipt.recipient := (HostEv.conn.inj (Option.some.inj (got.symm.trans readPair))).2
      rw [eq, receipt.receives] at closes
      cases closes

theorem handOffsOk_append_same {L M : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)}
    (hho : HandOffsOk L cs) (hcomp : HandOffsComplete L)
    (hM : ∀ nm x t, HostEv.conn nm x ∈ M → x.ev ≠ .entry (.wire (.closed t .handOff)))
    (hcs : ∀ n ∈ names L, cs' n = cs n)
    (hheld : ∀ i < L.length, held cs' (L.take i) = held cs (L.take i)) :
    HandOffsOk (L ++ M) cs' := by
  refine handOffsOk_append_non_handoff hho (fun i n tag t got closes _ => hcomp i n tag t got closes)
    hM ?_ hheld ?_
  · intro i nm0 x0 t c evs _ hi _ hcur0
    have hmem : nm0 ∈ names L := mem_names_of_conn_mem (List.mem_of_getElem? hi)
    exact ⟨c, evs, by rwa [hcs nm0 hmem], rfl, rfl, rfl⟩
  · intro i nm0 x0 t nm' y r m c evs hi1 hi hev hcur0 hnext hyev c' hinc' iss hiss'
    have hmem' : nm' ∈ names L := mem_names_of_conn_mem (List.mem_of_getElem? hnext)
    rw [hcs nm' hmem'] at hinc'
    obtain ⟨c0, evs0, hcur0', -, hrest⟩ := hho i nm0 x0 t hi hev
    rw [hcur0] at hcur0'
    obtain ⟨rfl, rfl⟩ := Option.some.inj hcur0'
    obtain ⟨nm1, _, _, _, _, hnext1, _, _, _, _, hisn⟩ := hrest hi1
    have hnm1 : nm1 = nm' := by
      rw [hnext] at hnext1
      exact (HostEv.conn.inj (Option.some.inj hnext1.symm)).1
    subst nm1
    exact hisn c' hinc' iss hiss'

/-- Appending ordinary host events preserves the reading of an untouched record
when earlier handoff and Timestamp observations are preserved. -/
theorem recReads_append_same {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log suffix : List (HostEv Message)}
    {cs cs' : Nat → List (Inc Message)} {nm : Nat}
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm log) (cs nm)
      (hostStaleOffer log cs nm) (hostHandedOff log cs nm))
    (sameLog : subLog nm (log ++ suffix) = subLog nm log) (sameRecords : cs' nm = cs nm)
    (donorFrame : ∀ i donor x t, i + 1 < log.length → log[i]? = some (.conn donor x) →
      x.ev = .entry (.wire (.closed t .handOff)) →
      (current (cs' donor) (subLog donor (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)) =
      (current (cs donor) (subLog donor (log.take i)).length).map
        (fun p => (p.1.pair, p.1.agreed, entries p.2)))
    (prefixFrame : ∀ i < log.length, ∀ n ∈ names (log.take i),
      (recordAt cs' (log.take i) n).listening = (recordAt cs (log.take i) n).listening ∧
      tsForNewAt cs' (log.take i) n = tsForNewAt cs (log.take i) n) :
    RecReads cfgOf secret tolPpm cfg (subLog nm (log ++ suffix)) (cs' nm)
      (hostStaleOffer (log ++ suffix) cs' nm) (hostHandedOff (log ++ suffix) cs' nm) := by
  have ⟨_, _, _, _, _, own, _, _, _⟩ := reads
  have offer := hostStaleOffer_append_same (suf := suffix) sameRecords own prefixFrame
  have empty : subLog nm suffix = [] := by
    have appended := (TcpLayerTopHandshakeHostLog.subLog_append nm log suffix).symm.trans
      (sameLog.trans (List.append_nil (subLog nm log)).symm)
    apply List.length_eq_zero_iff.mp
    have lengths := congrArg List.length appended
    simp only [List.length_append, List.length_nil] at lengths
    omega
  have inPrefix : ∀ i tag, (log ++ suffix)[i]? = some (.conn nm tag) → i < log.length := by
    intro i tag got
    by_contra outside
    rw [List.getElem?_append_right (Nat.le_of_not_lt outside)] at got
    have member := TcpLayerTopHandshakeHostLog.mem_subLog_of_mem_conn (List.mem_of_getElem? got)
    rw [empty] at member
    cases member
  have handed := hostHandedOff_append_same sameRecords
    (fun i _ _ _ recipient _ _ => inPrefix (i + 1) recipient) donorFrame
    (fun i bound n named => (prefixFrame i bound n named).1)
  rw [sameLog, sameRecords]
  refine recReads_replace_handedOff (h₁ := hostHandedOff log cs nm) ?_ ?_
  · intro c member notHanded
    exact (handed c (by rwa [sameRecords])).symm.trans notHanded
  · exact recReads_congr_staleOffer (fun c member i _ _ _ _ =>
      (offer c (by rwa [sameRecords]) i).symm) reads

end TcpLayerTopFrameToListen
