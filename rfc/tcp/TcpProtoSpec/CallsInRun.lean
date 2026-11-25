import TcpProtoSpec.SendStream

/-!
# The application's calls are carried out on an endless run

`EndpointFinished` says of a complete log that the application's CLOSE was
carried out by the FIN, its ABORT by the end of the connection, and its
active OPEN by the <SYN> (RFC 9293 §§3.10.1, 3.10.4, 3.10.5). Over endless
runs no rule said so: `NoIndefiniteBuffering` covers only data queued by
SEND, `RetransmittedInRun` only octets outstanding, `RepliesSent` only the
replies segment processing forms. An endpoint that took a CLOSE, an ABORT or
an active OPEN and then did nothing for ever met every rule over endless
runs. `CallsCarriedOutInRun` now says the calls are carried out.

* Three do-nothing endpoints, each a correct protocol log at every prefix:
  `closeIdle` (the connection of `EndpointSatisfiable.wit` up to the CLOSE,
  then only RECEIVE calls that find nothing), `abortIdle` (the same up to
  an ABORT instead), `openIdle` (an active OPEN, IP selecting the local
  address, then nothing). Each met `NoIndefiniteBuffering`,
  `ZeroWindowProbed` and `RetransmittedInRun` (`closeIdle_other_rules`,
  `abortIdle_other_rules`, `openIdle_other_rules`), and each is rejected by
  `CallsCarriedOutInRun` (`closeIdle_rejected`, `abortIdle_rejected`,
  `openIdle_rejected`).
* `witRun` (the whole connection of `wit`, then RECEIVE calls that find
  nothing) meets it (`witRun_calls`): its active OPEN sent the <SYN>, its
  CLOSE the FIN, and the connection ended.
-/

namespace TcpProtoSpec.CallsInRun

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.Satisfiable TcpProtoSpec.ZeroWindow
  TcpProtoSpec.EndpointSatisfiable

/-! ## A log, then RECEIVE calls that find nothing -/

/-- The RECEIVE calls after a log, from time `t0` on, one per millisecond. -/
def idleTail (t0 d : Nat) : List (Entry Unit) := (List.range d).map (fun j => .user (t0 + j) (.receive []))

/-- The log `l`, then a RECEIVE call that finds nothing every millisecond
from `t0` on. -/
def withIdle (l : List (Entry Unit)) (t0 : Nat) (n : Nat) : Entry Unit :=
  if h : n < l.length then l[n] else .user (t0 + (n - l.length)) (.receive [])

theorem withIdle_pre_le (l : List (Entry Unit)) (t0 n : Nat) (h : n ≤ l.length) :
    (List.range n).map (withIdle l t0) = l.take n := by
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, withIdle]
    simp only [show m < l.length from by simp at h1; omega, ↓reduceDIte]

theorem withIdle_pre_ge (l : List (Entry Unit)) (t0 d : Nat) :
    (List.range (l.length + d)).map (withIdle l t0) = l ++ idleTail t0 d := by
  induction d with
  | zero => rw [Nat.add_zero, withIdle_pre_le l t0 _ (Nat.le_refl _), List.take_length]; simp [idleTail]
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, ih]
    simp [idleTail, List.range_succ, withIdle]

theorem withIdle_pre_ge' (l : List (Entry Unit)) (t0 n : Nat) (h : l.length ≤ n) :
    (List.range n).map (withIdle l t0) = l ++ idleTail t0 (n - l.length) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [withIdle_pre_ge]
  congr 2
  omega

theorem withIdle_time (l : List (Entry Unit)) (t0 t : Nat) : ∃ n, t ≤ (withIdle l t0 n).time :=
  ⟨l.length + t, by simp [withIdle, Entry.time]⟩

theorem proj_idle (l : List (Entry Unit)) (t0 d : Nat) : proj (l ++ idleTail t0 d) = proj l := by
  simp only [proj, List.filterMap_append, idleTail, List.filterMap_map]
  have h : List.filterMap (Entry.event? ∘ fun j => (Entry.user (t0 + j) (.receive []) : Entry Unit))
      (List.range d) = [] := List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  rw [h, List.append_nil]

theorem idle_snoc (t0 d : Nat) : idleTail t0 (d + 1) = idleTail t0 d ++ [.user (t0 + d) (.receive [])] := by
  simp [idleTail, List.range_succ]

theorem sentNew_idle (a : Agreed) (l : List (Entry Unit)) (t0 d : Nat) :
    sentNew a (l ++ idleTail t0 d) = sentNew a l := by
  induction d with
  | zero => simp [idleTail]
  | succ d ih => rw [idle_snoc, ← List.append_assoc, SendStream.sentNew_snoc, ih]; rfl

theorem sendStream_idle (l : List (Entry Unit)) (t0 d : Nat) :
    sendStream (l ++ idleTail t0 d) = sendStream l := by
  induction d with
  | zero => simp [idleTail]
  | succ d ih => rw [idle_snoc, ← List.append_assoc, SendStream.sendStream_snoc, ih]; simp

theorem queued_idle (a : Agreed) (l : List (Entry Unit)) (t0 d : Nat) :
    queued a (l ++ idleTail t0 d) = queued a l := by
  simp [queued, written, sendStream_idle, sentNew_idle]

theorem any_idle (f : Entry Unit → Bool) (hf : ∀ t, f (.user t (.receive [])) = false)
    (l : List (Entry Unit)) (t0 d : Nat) : (l ++ idleTail t0 d).any f = l.any f := by
  simp [idleTail, List.any_append, hf]

/-- After the log, the run's protocol log is the log's. -/
theorem proj_withIdle_ge (l : List (Entry Unit)) (t0 n : Nat) (h : l.length ≤ n) :
    proj ((List.range n).map (withIdle l t0)) = proj l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [withIdle_pre_ge, proj_idle]

/-- Every prefix of the run's protocol log is a prefix of the log's. -/
theorem proj_withIdle (l : List (Entry Unit)) (t0 n : Nat) :
    ∃ m, proj ((List.range n).map (withIdle l t0)) = (proj l).take m := by
  rcases Nat.lt_or_ge n l.length with h | h
  · rw [withIdle_pre_le l t0 n (by omega)]
    have hp : (l.take n).filterMap Entry.event? <+: l.filterMap Entry.event? :=
      (List.take_prefix n l).filterMap _
    exact ⟨_, List.prefix_iff_eq_take.1 hp⟩
  · exact ⟨(proj l).length, by rw [proj_withIdle_ge l t0 n h, List.take_length]⟩

theorem withIdle_valid {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {l : List (Entry Unit)} (t0 : Nat)
    (hv : ValidTrace cfgOf secret net tolPpm a (proj l)) (n : Nat) :
    ValidTrace cfgOf secret net tolPpm a (proj ((List.range n).map (withIdle l t0))) := by
  obtain ⟨m, hm⟩ := proj_withIdle l t0 n
  rw [hm]
  exact Progress.validTrace_take m hv

/-! ## The do-nothing endpoints -/

/-- The connection of `wit` up to the application's CLOSE (entry 13), then
nothing. -/
def closeIdle : Nat → Entry Unit := withIdle (wit.take 14) 31

/-- The connection of `wit` up to the CLOSE, with an ABORT instead, then
nothing. -/
def abortIdle : Nat → Entry Unit := withIdle aborted 31

/-- An active OPEN, IP selecting the local address, then nothing. -/
def openIdle : Nat → Entry Unit := withIdle (wit.take 2) 1

theorem closeIdle_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (proj ((List.range n).map closeIdle)) :=
  withIdle_valid 31 (show ValidTrace _ _ _ _ _ (proj (wit.take 14)) from
    (show proj (wit.take 14) = witProto.take 7 from rfl) ▸ Progress.validTrace_take 7 wit_proto_valid) n

theorem abortIdle_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (proj ((List.range n).map abortIdle)) :=
  withIdle_valid 31 (show ValidTrace _ _ _ _ _ (proj aborted) from
    (show proj aborted = conn.take 6 from rfl) ▸ Progress.validTrace_take 6 conn_valid) n

theorem openIdle_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (proj ((List.range n).map openIdle)) :=
  withIdle_valid 1 (show ValidTrace _ _ _ _ _ (proj (wit.take 2)) from
    (show proj (wit.take 2) = conn.take 0 from rfl) ▸ Progress.validTrace_take 0 conn_valid) n

/-- The rules over endless runs that `l` then idle meets, when within `l`
every SEND is followed by its data, the peer's window is never zero, and at
the end of `l` nothing is queued or outstanding: `NoIndefiniteBuffering`,
`ZeroWindowProbed` and `RetransmittedInRun`. -/
theorem idle_other_rules (cfg : EndpointConfig) (l : List (Entry Unit)) (t0 : Nat)
    (hq : ∀ n ≤ l.length, 0 < queued agreed (l.take n) →
      ∃ k, n ≤ k ∧ k < l.length ∧ ∃ x m, l[k]? = some (.sent x m) ∧
        0 < newOctets agreed (proj (l.take k)) x.seg)
    (hqf : queued agreed l = 0)
    (hw : ∀ n ≤ l.length, ∀ b, peerAckWindow agreed (proj (l.take n)) ≠ some (b, 0))
    (ho : ∀ y, outstanding (sndState agreed (proj l)) y = false) :
    NoIndefiniteBuffering cfg exNet agreed (withIdle l t0) ∧ ZeroWindowProbed agreed (withIdle l t0) ∧
      RetransmittedInRun agreed (withIdle l t0) := by
  refine ⟨fun _ _ n hqn => ?_, fun _ n ⟨b, hb⟩ _ => ?_, fun _ n y _ => ?_⟩ <;> dsimp only at *
  · rcases Nat.lt_or_ge n l.length with h | h
    · rw [withIdle_pre_le l t0 n h.le] at hqn
      obtain ⟨k, hnk, hkl, x, mm, hk, hnew⟩ := hq n h.le hqn
      refine .inl ⟨k, x, mm, hnk, ?_, ?_⟩
      · simp only [withIdle, hkl, ↓reduceDIte]
        rw [List.getElem?_eq_getElem hkl] at hk
        exact Option.some.inj hk
      · rw [withIdle_pre_le l t0 k (by omega)]
        exact hnew
    · exfalso
      rw [withIdle_pre_ge' l t0 n h, queued_idle, hqf] at hqn
      exact Nat.lt_irrefl _ hqn
  · exfalso
    rcases Nat.lt_or_ge n l.length with h | h
    · rw [withIdle_pre_le l t0 n h.le] at hb
      exact hw n h.le b hb
    · rw [withIdle_pre_ge' l t0 n h, proj_idle, ← List.take_length (l := l)] at hb
      exact hw l.length (Nat.le_refl _) b hb
  · refine .inr (.inl ⟨l.length + n, by omega, ?_⟩)
    rw [withIdle_pre_ge, proj_idle]
    exact ho y

/-- Within `wit` up to its CLOSE, data is queued only between the SEND
(entry 6) and the segment carrying it (entry 7). -/
theorem queued_wit (l : List (Entry Unit)) (hl : l.take 8 = wit.take 8) (n : Nat) (hn : n ≤ l.length)
    (hlen : l.length = 14) (hq0 : ∀ n ≤ 14, n ≠ 7 → queued agreed (l.take n) = 0) :
    0 < queued agreed (l.take n) →
      ∃ k, n ≤ k ∧ k < l.length ∧ ∃ x m, l[k]? = some (.sent x m) ∧
        0 < newOctets agreed (proj (l.take k)) x.seg := by
  intro hq
  have h7 : n = 7 := by
    by_contra h
    rw [hq0 n (by omega) h] at hq
    exact Nat.lt_irrefl _ hq
  subst h7
  have h7 : l[7]? = some (.sent hello sendMore) := by
    rw [← List.getElem?_take_of_lt (show 7 < 8 by decide), hl]; rfl
  have ht : l.take 7 = wit.take 7 := by
    have := congrArg (List.take 7) hl
    simpa [List.take_take] using this
  exact ⟨7, Nat.le_refl _, by omega, hello, sendMore, h7, by rw [ht]; decide +kernel⟩

/-- Before `CallsCarriedOutInRun`, the endpoint that takes the CLOSE and
does nothing met every rule over endless runs. -/
theorem closeIdle_other_rules (cfg : EndpointConfig) :
    NoIndefiniteBuffering cfg exNet agreed closeIdle ∧ ZeroWindowProbed agreed closeIdle ∧
      RetransmittedInRun agreed closeIdle :=
  idle_other_rules cfg _ 31
    (fun n hn => queued_wit (wit.take 14) rfl n hn rfl (by decide +kernel))
    (by decide +kernel)
    (by intro n hn b hb
        have : ∀ n ≤ 14, (peerAckWindow agreed (proj ((wit.take 14).take n))).all
          (fun w => w.2 != 0) = true := by decide +kernel
        have := this n (by simp at hn; omega)
        rw [hb] at this; simp at this)
    (fun y => not_outstanding_of_eq _ (by decide +kernel) y)

/-- Likewise the endpoint that takes the ABORT and does nothing. -/
theorem abortIdle_other_rules (cfg : EndpointConfig) :
    NoIndefiniteBuffering cfg exNet agreed abortIdle ∧ ZeroWindowProbed agreed abortIdle ∧
      RetransmittedInRun agreed abortIdle :=
  idle_other_rules cfg _ 31
    (fun n hn => queued_wit aborted rfl n hn rfl (by decide +kernel))
    (by decide +kernel)
    (by intro n hn b hb
        have : ∀ n ≤ 14, (peerAckWindow agreed (proj (aborted.take n))).all
          (fun w => w.2 != 0) = true := by decide +kernel
        have := this n (by simp [aborted] at hn; omega)
        rw [hb] at this; simp at this)
    (fun y => not_outstanding_of_eq _ (by decide +kernel) y)

/-- Likewise the endpoint that takes the active OPEN and does nothing. -/
theorem openIdle_other_rules (cfg : EndpointConfig) :
    NoIndefiniteBuffering cfg exNet agreed openIdle ∧ ZeroWindowProbed agreed openIdle ∧
      RetransmittedInRun agreed openIdle :=
  idle_other_rules cfg _ 1
    (by intro n hn hq
        have : ∀ n ≤ 2, queued agreed ((wit.take 2).take n) = 0 := by decide +kernel
        rw [this n (by simp at hn; omega)] at hq
        exact absurd hq (Nat.lt_irrefl _))
    (by decide +kernel)
    (by intro n hn b hb
        have : ∀ n ≤ 2, (peerAckWindow agreed (proj ((wit.take 2).take n))).all
          (fun w => w.2 != 0) = true := by decide +kernel
        have := this n (by simp at hn; omega)
        rw [hb] at this; simp at this)
    (fun y => not_outstanding_of_none _ (by decide +kernel) y)

/-! ## They are rejected -/

/-- **Do nothing on CLOSE, for ever.** RFC 9293 §3.10.4, ESTABLISHED: "Queue
this until all preceding SENDs have been segmentized, then form a FIN
segment and send it." All of "hello" went out and was acknowledged, nothing
is queued, the connection is established, and no FIN ever goes out. -/
theorem closeIdle_rejected : ¬CallsCarriedOutInRun exNet agreed closeIdle := by
  intro h
  have hc := (h (withIdle_time _ 31) 14).2.1 (by
    dsimp only
    rw [show closeIdle = withIdle (wit.take 14) 31 from rfl, withIdle_pre_le _ _ 14 (by decide)]
    decide +kernel)
  have hge : ∀ k, 14 ≤ k → proj ((List.range k).map closeIdle) = witProto.take 7 := fun k hk =>
    proj_withIdle_ge _ 31 k (by rw [List.length_take, wit_length]; omega)
  dsimp only at hc
  rcases hc with ⟨k, hk, hf⟩ | ⟨k, hk, hall⟩
  · rw [hge k hk] at hf
    exact absurd hf (by decide +kernel)
  · rcases hall k (Nat.le_refl _) with ⟨hq, -⟩ | ⟨hph, -⟩
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show closeIdle = withIdle (wit.take 14) 31 from rfl,
        show 14 + d = (wit.take 14).length + d from rfl, withIdle_pre_ge, queued_idle] at hq
      exact absurd hq (by decide +kernel)
    · rw [hge k hk] at hph
      exact absurd hph (by decide +kernel)

/-- **Do nothing on ABORT, for ever.** RFC 9293 §3.10.5, ESTABLISHED: "Send a
reset segment ... Delete the TCB, enter CLOSED state, and return." The
connection never ends. -/
theorem abortIdle_rejected : ¬CallsCarriedOutInRun exNet agreed abortIdle := by
  intro h
  obtain ⟨k, hk, he⟩ := (h (withIdle_time _ 31) 14).1 (by
    dsimp only
    rw [show abortIdle = withIdle aborted 31 from rfl, withIdle_pre_le _ _ 14 (by decide)]
    decide +kernel)
  rw [show abortIdle = withIdle aborted 31 from rfl, proj_withIdle_ge _ 31 k (by simp [aborted]; omega)] at he
  exact absurd he (by decide +kernel)

/-- **Do nothing on an active OPEN, for ever.** RFC 9293 §3.10.1, CLOSED: "if
active and the remote socket is specified, issue a SYN segment". No <SYN>
ever goes out and the connection never ends. -/
theorem openIdle_rejected : ¬CallsCarriedOutInRun exNet agreed openIdle := by
  intro h
  rcases (h (withIdle_time _ 1) 0).2.2 0 none none rfl (by decide) (by decide +kernel) with
    ⟨k, x, m, hk, hx, -⟩ | ⟨k, -, he⟩
  · simp only [openIdle, withIdle] at hx
    split at hx
    · rename_i hk2
      have : k = 1 := by simp at hk2; omega
      subst this
      cases hx
    · cases hx
  · try dsimp only at he
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · rw [show openIdle = withIdle (wit.take 2) 1 from rfl, withIdle_pre_le _ _ k (by rw [List.length_take, wit_length]; omega)] at he
      have : ∀ k ≤ 2, ended (proj ((wit.take 2).take k)) = false := by decide +kernel
      rw [this k hk2.le] at he
      cases he
    · rw [show openIdle = withIdle (wit.take 2) 1 from rfl, proj_withIdle_ge _ 1 k (by rw [List.length_take, wit_length]; omega)] at he
      exact absurd he (by decide +kernel)

/-! ## A run that carries out its calls -/

/-- The whole connection of `wit`, then RECEIVE calls that find nothing. -/
def witRun : Nat → Entry Unit := withIdle wit (twEnd + 1)

theorem witRun_valid (n : Nat) :
    ValidTrace exWireCfgOf 0 exNet 0 agreed (proj ((List.range n).map witRun)) :=
  withIdle_valid _ wit_proto_valid n

/-- **Satisfiable.** `witRun` meets `CallsCarriedOutInRun`: its active OPEN
(entry 0) sent the <SYN> (entry 2), its CLOSE (entry 13) the FIN (entry
14), and the connection ended (entry 19); it made no ABORT. -/
theorem witRun_calls : CallsCarriedOutInRun exNet agreed witRun := by
  intro _ n
  have hend : ∀ k, 21 ≤ k → ended (proj ((List.range k).map witRun)) = true := by
    intro k hk
    rw [show witRun = withIdle wit (twEnd + 1) from rfl, proj_withIdle_ge _ _ k (by rw [wit_length]; omega)]
    decide +kernel
  refine ⟨fun hab => ?_, fun _ => .inl ⟨max n 21, Nat.le_max_left _ _, by
      rw [hend _ (Nat.le_max_right _ _)]; simp⟩, fun t l rt hn _ _ => ?_⟩
  · exfalso
    try dsimp only at hab
    rcases Nat.lt_or_ge n 21 with h | h
    · rw [show witRun = withIdle wit (twEnd + 1) from rfl, withIdle_pre_le _ _ n (by rw [wit_length]; omega)] at hab
      have : ∀ n ≤ 21, (wit.take n).any Entry.abortCall = false := by decide +kernel
      rw [this n h.le] at hab
      cases hab
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [show witRun = withIdle wit (twEnd + 1) from rfl, show 21 + d = wit.length + d from rfl,
        withIdle_pre_ge, any_idle _ (fun _ => rfl)] at hab
      exact absurd hab (by decide +kernel)
  · left
    rcases Nat.lt_or_ge n 21 with h | h
    · simp only [witRun, withIdle, show n < wit.length from h, ↓reduceDIte] at hn
      have hn' : wit[n]? = some (.user t (.openActive l false rt)) := by
        rw [List.getElem?_eq_getElem h]; exact congrArg some hn
      wit_at n hn'
      exact ⟨2, openSyn, sendMore, by decide, rfl, by decide +kernel⟩
    · have hn21 : ¬n < wit.length := by rw [wit_length]; omega
      simp only [witRun, withIdle, hn21, ↓reduceDIte] at hn
      cases hn

#print axioms closeIdle_rejected
#print axioms abortIdle_rejected
#print axioms openIdle_rejected
#print axioms closeIdle_other_rules
#print axioms abortIdle_other_rules
#print axioms openIdle_other_rules
#print axioms witRun_calls

end TcpProtoSpec.CallsInRun
