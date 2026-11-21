import Http2Progress
import Http2Run

set_option autoImplicit false

/-!
# Liveness over a connection (RFC 9113 §6.5.3, §6.7)

HTTP/2 runs over a TCP connection (§2: "HTTP/2 ... over TCP"), which carries
each endpoint's octets to the other in order and, on a network that keeps
delivering, completely. `Carries a b bb` states that for one direction:
what arrives in `b`'s receive buffer is what `a` wrote, in order, and
everything `a` writes arrives. This is the fairness the RFC assumes. The two
runs keep their own step counts; `Carries` relates only the octet streams,
so the statements below count frames (as `Conn.Run.RepliesSent` does)
rather than order the steps of one endpoint against the other's.

Under it, the RFC's promises of progress hold for two endless runs joined by
a connection both ways, when the peer conforms (`Conn.Run.RepliesSent`) and
both read promptly (§5.2.2, `Conn.Run.ReadsPromptly`):

* every PING an endpoint sends is answered with a PING ACK carrying the same
  data, which it receives (§6.7: `ping_answered`);
* every SETTINGS frame an endpoint sends is acknowledged, and it receives the
  acknowledgement (§6.5.3: `settings_acknowledged`).

`live_witness` shows the premises can hold, with a PING actually sent.
-/

namespace Http2.Properties.Liveness

open Http2 Http2.Properties.Progress

/-! ## Endless runs -/

theorem run_reachable (run : Conn.Run) : ∀ i, Conn.Reachable (run.state i)
  | 0 => by rw [run.start]; exact .init _ _
  | i + 1 => .step (run.env i) (run.event i) (run_reachable run i) (run.step i)

theorem step_open {env : Env} {c c' : Conn} {e : Event} (h : Conn.Step env c e c') :
    c.closed = false := by
  cases h with
  | send hv => exact (sendViolations_nil hv.1).1
  | _ => assumption

/-- No state of an endless run is closed. -/
theorem run_open (run : Conn.Run) (i : Nat) : (run.state i).closed = false :=
  step_open (run.step i)

theorem run_good (run : Conn.Run) (i : Nat) : Good (run.state i) :=
  good_of_reachable (run_reachable run i) (run_open run i)

theorem afterSend_magicReceived (c : Conn) (f : Frame) :
    (c.afterSend f).magicReceived = c.magicReceived := by
  unfold Conn.afterSend Conn.markProcessed
  simp only [apply_ite Conn.magicReceived, ite_self]
  split <;> (try split) <;> (try split) <;> rfl

theorem sendAll_magicReceived (c : Conn) (out : List Frame) :
    (c.sendAll out).magicReceived = c.magicReceived := by
  induction out generalizing c with
  | nil => rfl
  | cons f fs ih => rw [sendAll_cons, ih, afterSend_magicReceived]

theorem recvCommon_magicReceived (c : Conn) (h : FrameHeader) (d : Option Frame) :
    (c.recvCommon h d).magicReceived = c.magicReceived := by recvCommon_proj

theorem applyAccepted_magicReceived (c : Conn) (f : Frame) (n : Nat) :
    (c.applyAccepted f n).magicReceived = c.magicReceived := by aproj c Conn.magicReceived

theorem afterRecv_magicReceived (c : Conn) (h : FrameHeader) (p : Bytes) (r : Response) :
    (c.afterRecv h p r).magicReceived = c.magicReceived := by
  unfold Conn.afterRecv
  cases r <;> dsimp only <;> (repeat' split) <;>
    simp only [recvCommon_magicReceived, applyAccepted_magicReceived]

/-- What one step of an endless run can be, by what it reads: the client
magic, which it accepts (§3.4); one frame, which it accepts, discards or
answers with a stream error; or nothing. -/
theorem step_cases {env : Env} {c c' : Conn} {e : Event} (h : Conn.Step env c e c')
    (ho : c'.closed = false) :
    (∃ out, e = .magic clientMagic out ∧ c.magicReceived = false ∧ c'.magicReceived = true) ∨
    (∃ frame r out, e = .recv frame r out ∧ c.magicReceived = true ∧ c'.magicReceived = true ∧
      (∃ h p, parseHeader frame = some (h, p) ∧ p.length = h.length) ∧
      ((∃ f, r = .accept f) ∨ r = .discard ∨ ∃ s code, r = .streamError s code)) ∨
    ((∀ fr r out, e ≠ .recv fr r out) ∧ e.readOctets = [] ∧
      c'.magicReceived = c.magicReceived) := by
  cases h with
  | magicValid _ hm => exact Or.inl ⟨[], rfl, hm, rfl⟩
  | @magicInvalid octets code out _ _ _ _ _ _ =>
    exfalso
    have := sendAll_closed (c := { c with closed := true }) rfl out
    rw [ho] at this; exact absurd this (by decide)
  | @recv frame h p r out _ hm hp hl _ _ =>
    refine Or.inr (Or.inl ⟨frame, r, out, rfl, hm, ?_, ⟨h, p, hp, hl⟩, ?_⟩)
    · rw [sendAll_magicReceived, afterRecv_magicReceived]; exact hm
    · cases r with
      | accept f => exact Or.inl ⟨f, rfl⟩
      | discard => exact Or.inr (Or.inl rfl)
      | streamError s code => exact Or.inr (Or.inr ⟨s, code, rfl⟩)
      | connectionError code =>
        exfalso
        have := sendAll_closed (afterRecv_closed_error
          (c.observeSettings env h p (.connectionError code)) h p _ (Or.inl ⟨code, rfl⟩)) out
        rw [ho] at this; exact absurd this (by decide)
      | streamAndConnectionError s a b =>
        exfalso
        have := sendAll_closed (afterRecv_closed_error
          (c.observeSettings env h p (.streamAndConnectionError s a b)) h p _
          (Or.inr ⟨s, a, b, rfl⟩)) out
        rw [ho] at this; exact absurd this (by decide)
  | send => exact Or.inr (Or.inr ⟨(fun _ _ _ h => by cases h), rfl, afterSend_magicReceived _ _⟩)
  | peerSaw => exact Or.inr (Or.inr ⟨(fun _ _ _ h => by cases h), rfl, rfl⟩)
  | process => exact Or.inr (Or.inr ⟨(fun _ _ _ h => by cases h), rfl, rfl⟩)
  | eof => simp at ho
  | @eofSettings trailing code out _ _ _ _ =>
    exfalso
    have := sendAll_closed (c := { c with closed := true }) rfl out
    rw [ho] at this; exact absurd this (by decide)
  | close => simp at ho

/-! ## What a run reads -/

/-- The frames a run has read, one list of octets per frame, in order. -/
def reads (run : Conn.Run) : Nat → List Bytes
  | 0 => []
  | n + 1 => reads run n ++ (match run.event n with | .recv frame _ _ => [frame] | _ => [])

/-- The client magic, if the run reads it (a server, §3.4). -/
def magicOf (r : Role) : Bytes := if r = .server then clientMagic else []

/-- A frame as read: a 9-octet header and exactly the payload it announces. -/
def Split (r : Bytes) : Prop := ∃ h p, parseHeader r = some (h, p) ∧ p.length = h.length

/-- What an endless run has read: nothing yet (a server before the client
magic), or the client magic if it is a server, then whole frames. -/
theorem reads_shape (run : Conn.Run) : ∀ i,
    ((run.state i).magicReceived = false ∧ run.role = .server ∧ run.readBefore i = [] ∧
        reads run i = []) ∨
      ((run.state i).magicReceived = true ∧
        run.readBefore i = magicOf run.role ++ (reads run i).flatten ∧ ∀ r ∈ reads run i, Split r)
  | 0 => by
    rw [run.start]
    cases hr : run.role with
    | client => exact Or.inr ⟨by simp [Conn.init], by simp [Conn.Run.readBefore, reads, magicOf], by simp [reads]⟩
    | server => exact Or.inl ⟨by simp [Conn.init], rfl, rfl, rfl⟩
  | i + 1 => by
    have ih := reads_shape run i
    rcases step_cases (run.step i) (run_open run (i + 1)) with
      ⟨out, he, hm, hm'⟩ | ⟨frame, r, out, he, hm, hm', hsp, -⟩ | ⟨hnr, hro, hm'⟩
    · rcases ih with ⟨-, hrole, hrb, hrd⟩ | ⟨hm2, -⟩
      · refine Or.inr ⟨hm', ?_, ?_⟩
        · simp [Conn.Run.readBefore, hrb, he, Event.readOctets, reads, hrd, magicOf, hrole]
        · simp [reads, hrd, he]
      · rw [hm] at hm2; exact absurd hm2 (by decide)
    · rcases ih with ⟨hm2, -⟩ | ⟨-, hrb, hsplit⟩
      · rw [hm] at hm2; exact absurd hm2 (by decide)
      · refine Or.inr ⟨hm', ?_, ?_⟩
        · simp [Conn.Run.readBefore, hrb, he, Event.readOctets, reads]
        · intro x hx
          simp only [reads, he, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hsplit x hx
          · exact hsp
    · have hrd : reads run (i + 1) = reads run i := by
        show reads run i ++ (match run.event i with | .recv frame _ _ => [frame] | _ => []) = _
        cases he : run.event i with
        | recv fr r out => exact absurd he (hnr fr r out)
        | _ => simp
      have hrb : run.readBefore (i + 1) = run.readBefore i := by
        simp [Conn.Run.readBefore, hro]
      rw [hrd, hrb, hm']
      exact ih

/-! ## What a run writes -/

/-- The frames a run sends in its first `n` events, in order. -/
def frames (run : Conn.Run) : Nat → List Frame
  | 0 => []
  | n + 1 => frames run n ++ (run.event n).sentFrames

/-- The octets a run writes in its first `n` events: a client's magic first
(§3.4: "The client sends the client connection preface as the first
application data octets of a connection"), then each frame it sends. -/
def written (run : Conn.Run) (n : Nat) : Bytes :=
  magicOf run.role.peer ++ ((frames run n).map encode).flatten

theorem sent_eq_countP (run : Conn.Run) (q : Frame → Bool) : ∀ n,
    run.sent q n = (frames run n).countP q
  | 0 => rfl
  | n + 1 => by
    simp only [Conn.Run.sent, sumBelow] at *
    rw [show sumBelow (fun k => ((run.event k).sentFrames.filter q).length) n = run.sent q n from rfl,
      sent_eq_countP run q n, frames, List.countP_append, List.countP_eq_length_filter,
      List.countP_eq_length_filter]

theorem frames_prefix (run : Conn.Run) {m n : Nat} (h : m ≤ n) : frames run m <+: frames run n := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem sendValid_payload {c : Conn} {f : Frame} (h : SendValid c f) : f.payload.length < 2 ^ 24 := by
  have h1 := h.1
  unfold sendViolations at h1
  simp only [List.append_eq_nil_iff] at h1
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h1
  simp at h2
  omega

theorem sendsValid_payload : ∀ {c : Conn} {fs : List Frame}, SendsValid c fs →
    ∀ f ∈ fs, f.payload.length < 2 ^ 24
  | _, [], _ => fun _ h => by cases h
  | _, _ :: _, ⟨hf, hfs⟩ => fun f h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact sendValid_payload hf
    · exact sendsValid_payload hfs f h

theorem responseFrames_payload {base : Conn} {vs : List Violation} {r : Response}
    {out : List Frame} (h : ResponseFrames base vs r out) : ∀ f ∈ out, f.payload.length < 2 ^ 24 := by
  intro f hf
  cases r with
  | accept => rw [show out = [] from h] at hf; cases hf
  | discard => rw [show out = [] from h] at hf; cases hf
  | streamError s code =>
    obtain ⟨pre, rfl, -, hpre, -, -⟩ := h
    rcases List.mem_append.mp hf with hf | hf
    · exact sendsValid_payload hpre f hf
    · simp only [List.mem_singleton] at hf; subst hf
      simp [Frame.payload, Http2.Properties.length_beBytes]
  | connectionError code =>
    rcases h with ⟨rfl, -⟩ | ⟨pre, last, dbg, rfl, -, hpre, -, -, -, hg⟩
    · cases hf
    · rcases List.mem_append.mp hf with hf | hf
      · exact sendsValid_payload hpre f hf
      · simp only [List.mem_singleton] at hf; subst hf
        exact sendValid_payload hg
  | streamAndConnectionError s a b =>
    obtain ⟨pre, last, dbg, rfl, -, hpre, -, -, hg⟩ := h
    rcases List.mem_append.mp hf with hf | hf
    · exact sendsValid_payload hpre f hf
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · simp [Frame.payload, Http2.Properties.length_beBytes]
      · exact sendValid_payload hg

/-- Every frame a step sends has a payload the 24-bit Length field can carry
(§4.1). -/
theorem step_payload {env : Env} {c c' : Conn} {e : Event} (h : Conn.Step env c e c') :
    ∀ f ∈ e.sentFrames, f.payload.length < 2 ^ 24 := by
  cases h with
  | magicValid => intro f hf; cases hf
  | magicInvalid _ _ _ _ _ hr => exact responseFrames_payload hr
  | recv _ _ _ _ _ hr => exact responseFrames_payload hr
  | send hv =>
    intro f hf
    simp only [Event.sentFrames, List.mem_singleton] at hf
    subst hf
    exact sendValid_payload hv
  | eofSettings _ _ _ hr => exact responseFrames_payload hr
  | _ => intro f hf; cases hf

theorem frames_payload (run : Conn.Run) : ∀ n, ∀ f ∈ frames run n, f.payload.length < 2 ^ 24
  | 0 => fun _ h => by cases h
  | n + 1 => fun f h => by
    rcases List.mem_append.mp h with h | h
    · exact frames_payload run n f h
    · exact step_payload (run.step n) f h

/-! ## Reading frames off the octet stream (§4.1) -/

theorem encodeHeader_length (h : FrameHeader) : (encodeHeader h).length = 9 := by
  simp [encodeHeader, Http2.Properties.length_beBytes]

theorem nine_of_length {l : Bytes} (h : l.length = 9) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩

/-- §4.1: the header is the first 9 octets; what follows is the rest. -/
theorem parseHeader_nine {l : Bytes} (h : l.length = 9) :
    ∃ hdr, ∀ rest, parseHeader (l ++ rest) = some (hdr, rest) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, rfl⟩ := nine_of_length h
  exact ⟨_, fun _ => rfl⟩

/-- A frame's encoding reads back with a header whose Length is the payload's
length, when that fits in 24 bits. -/
theorem parseHeader_encode (f : Frame) (hl : f.payload.length < 2 ^ 24) :
    ∃ hdr, parseHeader (encode f) = some (hdr, f.payload) ∧ hdr.length = f.payload.length := by
  unfold encode encodeHeader
  obtain ⟨a, b, c, habc⟩ := Http2.Properties.three_of_length
    (Http2.Properties.length_beBytes f.header.length 3)
  obtain ⟨s0, s1, s2, s3, hs⟩ := Http2.Properties.four_of_length
    (Http2.Properties.length_beBytes ((if f.header.reserved then 2 ^ 31 else 0) + f.header.streamId) 4)
  rw [habc, hs]
  refine ⟨_, rfl, ?_⟩
  show beNat [a, b, c] = f.payload.length
  rw [← habc, Http2.Properties.beBytes_of_lt (by simpa [Frame.header] using hl)]
  rfl

theorem split_length {r : Bytes} (hs : Split r) :
    ∃ hdr, 9 ≤ r.length ∧ r.length = 9 + hdr.length ∧ parseHeader (r.take 9 ++ []) = some (hdr, []) := by
  obtain ⟨h, p, hp, hl⟩ := hs
  have h9 : 9 ≤ r.length := by
    unfold parseHeader at hp
    split at hp
    · simp
    · simp at hp
  have hr : r = r.take 9 ++ r.drop 9 := (List.take_append_drop 9 r).symm
  obtain ⟨hdr, hhdr⟩ := parseHeader_nine (l := r.take 9) (by simp; omega)
  rw [hr, hhdr] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  refine ⟨hdr, h9, ?_, hhdr []⟩
  simp at hl
  omega

/-- §4.1: reading whole frames off what a sender wrote gives back the
sender's frames, one by one. -/
theorem reads_frames : ∀ (R : List Bytes) (F : List Frame), (∀ r ∈ R, Split r) →
    (∀ f ∈ F, f.payload.length < 2 ^ 24) → R.flatten <+: (F.map encode).flatten →
    R = (F.take R.length).map encode
  | [], _, _, _, _ => rfl
  | r :: R, [], hR, _, hp => by
    obtain ⟨hdr, h9, -, -⟩ := split_length (hR r List.mem_cons_self)
    have := hp.length_le
    simp only [List.flatten_cons, List.map_nil, List.flatten_nil, List.length_append,
      List.length_nil] at this
    omega
  | r :: R, f :: F, hR, hF, hp => by
    obtain ⟨hdr, h9, hlen, hpr⟩ := split_length (hR r List.mem_cons_self)
    obtain ⟨hf, hpf, hfl⟩ := parseHeader_encode f (hF f List.mem_cons_self)
    obtain ⟨t, ht⟩ := hp
    simp only [List.flatten_cons, List.map_cons, List.append_assoc] at ht
    have he9 : 9 ≤ (encode f).length := by simp [encode, encodeHeader_length]
    have hel : (encode f).length = 9 + f.payload.length := by simp [encode, encodeHeader_length]
    have htake : r.take 9 = (encode f).take 9 := by
      have h1 := congrArg (List.take 9) ht
      rwa [List.take_append_of_le_length h9, List.take_append_of_le_length he9] at h1
    have hh : hdr = hf := by
      have e1 := hpr
      obtain ⟨hdr', hhdr'⟩ := parseHeader_nine (l := (encode f).take 9) (by simp; omega)
      have e2 : parseHeader ((encode f).take 9 ++ (encode f).drop 9) = some (hf, f.payload) := by
        rw [List.take_append_drop]; exact hpf
      rw [hhdr'] at e2
      rw [htake, hhdr'] at e1
      simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
      rw [← e1.1, e2.1]
    have hrl : r.length = (encode f).length := by rw [hlen, hel, hh, hfl]
    obtain ⟨rfl, hrest⟩ := List.append_inj ht hrl
    have ih := reads_frames R F (fun x hx => hR x (List.mem_cons_of_mem _ hx))
      (fun x hx => hF x (List.mem_cons_of_mem _ hx)) ⟨t, by rw [← hrest]⟩
    rw [List.length_cons, List.take_succ_cons, List.map_cons, ← ih]

/-! ## The connection -/

/-- One direction of the TCP connection HTTP/2 runs over (§2): the octets
that arrive in `b`'s receive buffer are octets `a` wrote, in order, and every
octet `a` writes arrives (a fair network). -/
structure Carries (a b : Conn.Run) (bb : b.Buffer) : Prop where
  inOrder : ∀ i, ∃ n, bb.arrived i <+: written a n
  fair : ∀ n, ∃ i, written a n <+: bb.arrived i

theorem readBefore_mono (run : Conn.Run) {i j : Nat} (h : i ≤ j) :
    run.readBefore i <+: run.readBefore j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (List.prefix_append _ _)

theorem arrived_mono {run : Conn.Run} (b : run.Buffer) {i j : Nat} (h : i ≤ j) :
    b.arrived i <+: b.arrived j := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (b.grows _)

/-- A frame starts the octets: a complete frame is available (§4.1). -/
theorem splitFrame_encode_append (f : Frame) (hl : f.payload.length < 2 ^ 24) (x : Bytes) :
    (splitFrame (encode f ++ x)).isSome = true := by
  obtain ⟨hdr, hp, hlen⟩ := parseHeader_encode f hl
  obtain ⟨hdr', hh⟩ := parseHeader_nine (encodeHeader_length f.header)
  have e1 : parseHeader (encode f) = some (hdr', f.payload) := hh f.payload
  rw [hp] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  have e2 : parseHeader (encode f ++ x) = some (hdr', f.payload ++ x) := by
    rw [encode, List.append_assoc]; exact hh _
  unfold splitFrame
  rw [e2, ← e1.1]
  simp [hlen]

/-- §5.2.2: a reader that reads promptly reads, in the end, everything the
writer wrote: after the client magic, frame by frame. -/
theorem catches_up {a b : Conn.Run} {bb : b.Buffer} (hc : Carries a b bb)
    (hrole : b.role = a.role.peer) (hp : b.ReadsPromptly bb) (n : Nat) :
    ∃ i, written a n <+: b.readBefore i := by
  obtain ⟨i0, hi0⟩ := hc.fair n
  let T := written a n
  -- One more read happens whenever the reader is behind.
  have more : ∀ i, i0 ≤ i → ¬ T <+: b.readBefore i →
      ∃ j, i ≤ j ∧ (b.readBefore i).length < (b.readBefore (j + 1)).length := by
    intro i hi hnot
    have hTi : T <+: bb.arrived i := hi0.trans (arrived_mono bb hi)
    have hri : b.readBefore i <+: bb.arrived i := bb.readBefore_arrived i
    have hrT : b.readBefore i <+: T := by
      rcases List.prefix_or_prefix_of_prefix hri hTi with h | h
      · exact h
      · exact absurd h hnot
    have hav : bb.Available i := by
      rcases reads_shape b i with ⟨hm, hsrv, hrb, -⟩ | ⟨hm, hrb, hsplit⟩
      · left
        refine ⟨hm, ?_⟩
        have hl := hTi.length_le
        have : clientMagic.length ≤ T.length := by
          simp [T, written, ← hrole, hsrv, magicOf]
        simp only [Conn.Run.Buffer.unread, hrb, List.length_nil, List.drop_zero]
        omega
      · right
        refine ⟨hm, ?_⟩
        have hT : T = magicOf b.role ++ ((frames a n).map encode).flatten := by
          simp [T, written, hrole]
        rw [hrb, hT] at hrT
        have hrd := (List.prefix_append_right_inj _).mp hrT
        have hfr := reads_frames (reads b i) (frames a n) hsplit (frames_payload a n) hrd
        have hk : (reads b i).length < (frames a n).length := by
          refine Nat.lt_of_not_le fun hge => hnot ?_
          rw [hrb, hT, hfr, List.take_of_length_le hge]
          exact List.prefix_refl _
        obtain ⟨t, ht⟩ := hTi
        have hsplitT : T = b.readBefore i ++
            (((frames a n).drop (reads b i).length).map encode).flatten := by
          obtain ⟨k, hkdef⟩ : ∃ k, k = (reads b i).length := ⟨_, rfl⟩
          have hfr' : reads b i = ((frames a n).take k).map encode := hkdef ▸ hfr
          rw [← hkdef, hT, hrb, hfr', List.append_assoc]
          congr 1
          rw [← List.flatten_append, ← List.map_append, List.take_append_drop]
        obtain ⟨f, rest, hfr2⟩ : ∃ f rest, (frames a n).drop (reads b i).length = f :: rest := by
          cases hd : (frames a n).drop (reads b i).length with
          | nil => simp at hd; omega
          | cons f rest => exact ⟨f, rest, rfl⟩
        have hfmem : f ∈ frames a n := by
          have : f ∈ (frames a n).drop (reads b i).length := by rw [hfr2]; exact List.mem_cons_self
          exact List.mem_of_mem_drop this
        have hun : bb.unread i = encode f ++ ((rest.map encode).flatten ++ t) := by
          simp only [Conn.Run.Buffer.unread]
          rw [← ht, hsplitT, hfr2]
          simp
        rw [hun]
        exact splitFrame_encode_append f (frames_payload a n f hfmem) _
    obtain ⟨j, hij, hj⟩ := hp i hav
    refine ⟨j, hij, ?_⟩
    have h1 := (readBefore_mono b hij).length_le
    have h2 : b.readBefore (j + 1) = b.readBefore j ++ (b.event j).readOctets := rfl
    have h3 : 0 < (b.event j).readOctets.length := List.length_pos_iff.mpr hj
    rw [h2, List.length_append]
    omega
  -- Induction on how far behind the reader is.
  have main : ∀ m i, i0 ≤ i → T.length - (b.readBefore i).length ≤ m → ∃ i', T <+: b.readBefore i' := by
    intro m
    induction m with
    | zero =>
      intro i hi hm
      by_cases hT : T <+: b.readBefore i
      · exact ⟨i, hT⟩
      · obtain ⟨j, hij, hj⟩ := more i hi hT
        have hTj : T <+: bb.arrived (j + 1) := hi0.trans (arrived_mono bb (by omega))
        rcases List.prefix_or_prefix_of_prefix (bb.readBefore_arrived (j + 1)) hTj with h | h
        · have := h.length_le; omega
        · exact ⟨j + 1, h⟩
    | succ m ih =>
      intro i hi hm
      by_cases hT : T <+: b.readBefore i
      · exact ⟨i, hT⟩
      · obtain ⟨j, hij, hj⟩ := more i hi hT
        exact ih (j + 1) (by omega) (by omega)
  exact main _ i0 (Nat.le_refl _) (Nat.le_refl _)

/-! ## Frames on stream 0 are accepted (§6.5, §6.7) -/

/-- A SETTINGS or PING frame: on stream 0, of the type. -/
def Conn0 (h : FrameHeader) : Prop :=
  h.streamId = 0 ∧ (FrameType.ofNat h.type = .settings ∨ FrameType.ofNat h.type = .ping)

theorem allConn_reported {env : Env} {c : Conn} {s : Nat} {pre : List Violation}
    (hp : ∀ v ∈ pre, v.scope = .connection) :
    ∀ v ∈ afterPeerReset c s (afterStreamReported env c s pre), v.scope = .connection := by
  have h1 : ∀ v ∈ afterStreamReported env c s pre, v.scope = .connection := by
    unfold afterStreamReported
    split
    · intro v hv
      obtain ⟨w, hw, hwv⟩ := List.mem_filterMap.mp hv
      have := hp w hw
      split at hwv
      · split at hwv
        · simp only [Option.some.injEq] at hwv; rw [← hwv]; exact this
        · simp at hwv
      · simp only [Option.some.injEq] at hwv; rw [← hwv]; exact this
    · exact hp
  unfold afterPeerReset
  split
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have := h1 w hw
    split <;> exact this
  · exact h1

/-- §6.5, §6.7: every rule a SETTINGS or PING frame on stream 0 can break is
a rule of the connection. -/
theorem conn0_violations (env : Env) (c : Conn) {h : FrameHeader} {p : Bytes} {f : Frame}
    (view : Settings) (h0 : Conn0 h) (hd : decodeFrame h p = some f) :
    ∀ v ∈ receiveViolationsAt env c h p view, v.scope = .connection := by
  obtain ⟨hs, ht⟩ := h0
  have hfr : f.fragment = none := by
    have := (decode_frameType hd).1
    rcases ht with ht | ht <;> rw [ht] at this <;> cases f <;> simp_all [Frame.frameType, Frame.fragment]
  unfold receiveViolationsAt
  apply allConn_reported
  intro v hv
  simp only [List.mem_append] at hv
  rcases hv with (((hv | hv) | hv) | hv) | hv
  · unfold frameLevelViolations at hv
    simp only [List.mem_append] at hv
    rcases hv with ((((hv | hv) | hv) | hv) | hv) | hv
    · unfold sizeLimitViolations at hv
      split at hv
      · simp only [List.mem_singleton] at hv; subst hv
        rcases ht with ht | ht <;> simp [sizeViolation, sizeScope, ht, hs]
      · cases hv
    · unfold fieldBlockViolations at hv
      split at hv <;> (try split at hv) <;> simp_all [Violation.conn]
    · unfold streamIdViolations at hv
      split at hv <;> (try split at hv) <;> simp_all
    · unfold structuralViolations at hv
      rcases ht with ht | ht <;> simp only [ht] at hv
      · simp only [List.mem_append] at hv
        rcases hv with hv | hv <;> (split at hv) <;> simp_all [Violation.conn]
      · split at hv <;> simp_all [Violation.conn]
    · unfold prefaceViolations at hv
      split at hv <;> simp_all [Violation.conn]
    · unfold compressionViolations at hv
      rw [hd] at hv
      simp [hfr] at hv
  · unfold stateViolations at hv
    rcases ht with ht | ht <;> simp [ht, hs] at hv
  · rw [hd] at hv
    split at hv
    · unfold settingsViolations initialWindowViolations at hv
      simp only [List.mem_append, List.mem_flatMap] at hv
      rcases hv with ⟨q, -, hq⟩ | ⟨q, -, hq⟩
      · unfold settingValueViolations at hq
        split at hq <;> (try split at hq) <;> simp_all [Violation.conn] <;>
          (rcases hq with h | ⟨-, h⟩ <;> rw [h])
      · split at hq <;> simp_all [Violation.conn]
    · next hpp =>
      obtain rfl := Option.some.inj hpp
      have := (decode_frameType hd).1
      rcases ht with ht | ht <;> simp [Frame.frameType, ht] at this
    · next hwu =>
      obtain rfl := Option.some.inj hwu
      have := (decode_frameType hd).1
      rcases ht with ht | ht <;> simp [Frame.frameType, ht] at this
    · next hda =>
      obtain rfl := Option.some.inj hda
      have := (decode_frameType hd).1
      rcases ht with ht | ht <;> simp [Frame.frameType, ht] at this
    · cases hv
  · unfold resourceViolations at hv
    split at hv
    · rcases ht with ht | ht <;> simp [ht, hs, Violation.mayConn] at hv <;> simp [hv]
    · cases hv
  · unfold timeoutViolations at hv
    split at hv <;> simp_all [Violation.mayConn]

/-- In an endless run, a SETTINGS or PING frame on stream 0 that decodes is
accepted: no error can be reported for it without closing the connection
(all its rules are connection rules), and stream 0 is neither excluded by
GOAWAY (§6.8) nor reset (§5.4.2). -/
theorem conn0_accepted (run : Conn.Run) (i : Nat) {frame : Bytes} {r : Response}
    {out : List Frame} (he : run.event i = .recv frame r out) {h : FrameHeader} {p : Bytes}
    (hp : parseHeader frame = some (h, p)) (h0 : Conn0 h) {f : Frame}
    (hd : decodeFrame h p = some f) : r = .accept f := by
  have hg := run_good run i
  have ho := run_open run (i + 1)
  have hs := run.step i
  rw [he] at hs
  generalize run.state (i + 1) = c' at hs ho
  generalize run.state i = c at hs hg
  generalize run.env i = env at hs
  cases hs with
  | @recv _ h' p' _ _ _ _ hp' _ hra _ =>
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    have hdisc : c.discardable h.streamId = false := by
      unfold Conn.discardable
      rw [h0.1]
      split <;> simp [Role.initiates]
    have hres : c.resetSent h.streamId = false := by
      unfold Conn.resetSent Conn.streamState
      rw [h0.1, Streams.state_zero hg.zero]
    cases r with
    | accept f' =>
      obtain ⟨view, -, -, -, hdf⟩ := hra
      rw [hd] at hdf
      rw [Option.some.inj hdf]
    | discard =>
      obtain ⟨view, -, hdr, -⟩ := hra
      rw [hdisc, hres] at hdr
      simp at hdr
    | streamError s code =>
      obtain ⟨hne, hall⟩ := hra
      obtain ⟨view, hview⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨-, -, ⟨v, hv, hsc, -⟩, -⟩ := hall view hview
      rw [conn0_violations _ c view h0 hd v hv] at hsc
      cases hsc
    | connectionError code =>
      exfalso
      have := sendAll_closed (afterRecv_closed_error
        (c.observeSettings env h p (.connectionError code)) h p _ (Or.inl ⟨code, rfl⟩)) out
      rw [ho] at this; exact absurd this (by decide)
    | streamAndConnectionError s a b =>
      exfalso
      have := sendAll_closed (afterRecv_closed_error
        (c.observeSettings env h p (.streamAndConnectionError s a b)) h p _
        (Or.inr ⟨s, a, b, rfl⟩)) out
      rw [ho] at this; exact absurd this (by decide)

/-! ## Every frame of a kind a writer sends, the reader accepts -/

theorem received_succ (run : Conn.Run) (q : Frame → Bool) (i : Nat) :
    run.received q (i + 1) = run.received q i +
      (match (run.event i).accepted with | some f => if q f then 1 else 0 | none => 0) := rfl

theorem reads_succ (run : Conn.Run) (i : Nat) :
    reads run (i + 1) = reads run i ++
      (match run.event i with | .recv frame _ _ => [frame] | _ => []) := rfl

/-- Counting what a reader accepts: if the frames it has read are the
encodings of `G`, it has accepted at least as many frames of kind `q'` as
`G` has frames of kind `q`, when each frame of kind `q` reads back as one of
kind `q'` on stream 0. -/
theorem received_ge (run : Conn.Run) (q q' : Frame → Bool) (P : Frame → Prop)
    (hq : ∀ g, P g → q g = true → ∃ h g', parseHeader (encode g) = some (h, g.payload) ∧
      Conn0 h ∧ decodeFrame h g.payload = some g' ∧ q' g' = true) :
    ∀ i (G : List Frame), reads run i = G.map encode → (∀ g ∈ G, P g) →
      G.countP q ≤ run.received q' i
  | 0, G, hG, _ => by
    have : G = [] := by
      have : (G.map encode) = [] := hG.symm
      simpa using this
    subst this; simp
  | i + 1, G, hG, hP => by
    rw [reads_succ] at hG
    cases he : run.event i with
    | recv frame r out =>
      rw [he] at hG
      simp only at hG
      obtain ⟨G', last, hGs, h1, h2⟩ : ∃ G' last, G = G' ++ last ∧ reads run i = G'.map encode ∧
          [frame] = last.map encode := by
        obtain ⟨l1, l2, h1, h2, h3⟩ := List.map_eq_append_iff.mp hG.symm
        exact ⟨l1, l2, h1, h2.symm, h3.symm⟩
      obtain ⟨g, rfl, rfl⟩ : ∃ g, last = [g] ∧ frame = encode g := by
        cases last with
        | nil => simp at h2
        | cons g t =>
          cases t with
          | nil => simp at h2; exact ⟨g, rfl, h2⟩
          | cons _ _ => simp at h2
      subst hGs
      have ih := received_ge run q q' P hq i G' h1
        (fun x hx => hP x (List.mem_append_left _ hx))
      rw [received_succ, he, List.countP_append]
      by_cases hqg : q g = true
      · obtain ⟨h, g', hp, h0, hd, hq'⟩ := hq g (hP g (by simp)) hqg
        have hr := conn0_accepted run i he hp h0 hd
        subst hr
        simp [Event.accepted, hq', hqg]
        omega
      · simp [hqg]
        omega
    | _ =>
      rw [he] at hG
      simp only [List.append_nil] at hG
      have ih := received_ge run q q' P hq i G hG hP
      rw [received_succ]
      omega

theorem written_mono (run : Conn.Run) {m n : Nat} (h : m ≤ n) : written run m <+: written run n := by
  unfold written
  obtain ⟨t, ht⟩ := frames_prefix run h
  refine ⟨(t.map encode).flatten, ?_⟩
  rw [← ht]
  simp

theorem encode_ne_nil (f : Frame) : encode f ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [encode, encodeHeader_length] at this

/-- If the encodings of `F` begin the encodings of `G`, and `F` and `G` are
both prefixes of one list of frames, `F` is a prefix of `G`. -/
theorem prefix_of_encoded {F G H : List Frame} (hF : F <+: H) (hG : G <+: H)
    (he : (F.map encode).flatten <+: (G.map encode).flatten) : F <+: G := by
  rcases List.prefix_or_prefix_of_prefix hF hG with h | h
  · exact h
  · obtain ⟨t, rfl⟩ := h
    cases t with
    | nil => simp
    | cons x t =>
      exfalso
      have := he.length_le
      simp only [List.map_append, List.flatten_append, List.length_append, List.map_cons,
        List.flatten_cons] at this
      have := List.length_pos_iff.mpr (encode_ne_nil x)
      omega

/-- Over a connection (`Carries`), a reader that reads promptly accepts every
frame of kind `q` the writer sends, read as a frame of kind `q'`, when such
frames are SETTINGS or PING frames on stream 0 that decode. -/
theorem transfer {a b : Conn.Run} {bb : b.Buffer} (hc : Carries a b bb)
    (hrole : b.role = a.role.peer) (hpr : b.ReadsPromptly bb) (q q' : Frame → Bool)
    (hq : ∀ g, (∃ m, g ∈ frames a m) → q g = true → ∃ h g',
      parseHeader (encode g) = some (h, g.payload) ∧ Conn0 h ∧
      decodeFrame h g.payload = some g' ∧ q' g' = true) (n : Nat) :
    ∃ i, a.sent q n ≤ b.received q' i := by
  obtain ⟨i, hi⟩ := catches_up hc hrole hpr n
  refine ⟨i, ?_⟩
  rw [sent_eq_countP]
  obtain ⟨N0, hN0⟩ := hc.inOrder i
  let N := max N0 n
  have hrN : b.readBefore i <+: written a N :=
    (bb.readBefore_arrived i).trans (hN0.trans (written_mono a (Nat.le_max_left _ _)))
  rcases reads_shape b i with ⟨-, -, hrb, -⟩ | ⟨-, hrb, hsplit⟩
  · rw [hrb] at hi
    have : frames a n = [] := by
      have hl := hi.length_le
      cases hf : frames a n with
      | nil => rfl
      | cons f fs =>
        exfalso
        simp only [written, hf, List.map_cons, List.flatten_cons, List.length_append,
          List.length_nil] at hl
        have := List.length_pos_iff.mpr (encode_ne_nil f)
        omega
    rw [this]; simp
  · have hmag : magicOf b.role = magicOf a.role.peer := by rw [hrole]
    rw [hrb] at hi hrN
    simp only [written, ← hmag] at hi hrN
    have hi' := (List.prefix_append_right_inj _).mp hi
    have hrN' := (List.prefix_append_right_inj _).mp hrN
    have hfr := reads_frames (reads b i) (frames a N) hsplit (frames_payload a N) hrN'
    have hpre : frames a n <+: (frames a N).take (reads b i).length := by
      apply prefix_of_encoded (H := frames a N) (frames_prefix a (Nat.le_max_right _ _))
        (List.take_prefix _ _)
      rw [← hfr]; exact hi'
    have hge := received_ge b q q' (fun g => ∃ m, g ∈ frames a m)
      (fun g hg hqg => hq g hg hqg) i _ hfr
      (fun g hg => ⟨N, List.mem_of_mem_take hg⟩)
    exact Nat.le_trans hpre.countP_le hge

/-! ## What the frames a run sends look like -/

/-- Every frame a step sends is one `SendValid` allowed in some state, or the
RST_STREAM of a stream error. -/
theorem step_frames_valid {env : Env} {c c' : Conn} {e : Event} (h : Conn.Step env c e c') :
    ∀ f ∈ e.sentFrames, (∃ d, SendValid d f) ∨ ∃ s code, f = .rstStream s code := by
  have resp : ∀ {base : Conn} {vs : List Violation} {r : Response} {out : List Frame},
      ResponseFrames base vs r out →
      ∀ f ∈ out, (∃ d, SendValid d f) ∨ ∃ s code, f = .rstStream s code := by
    intro base vs r out hr f hf
    have pre_ok : ∀ {d : Conn} {pre : List Frame}, SendsValid d pre → f ∈ pre → ∃ d', SendValid d' f := by
      intro d pre hv hm
      induction pre generalizing d with
      | nil => cases hm
      | cons g gs ih =>
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨d, hv.1⟩
        · exact ih hv.2 hm
    cases r with
    | accept => rw [show out = [] from hr] at hf; cases hf
    | discard => rw [show out = [] from hr] at hf; cases hf
    | streamError s code =>
      obtain ⟨pre, rfl, -, hpre, -, -⟩ := hr
      rcases List.mem_append.mp hf with hf | hf
      · exact Or.inl (pre_ok hpre hf)
      · simp only [List.mem_singleton] at hf; exact Or.inr ⟨s, code, hf⟩
    | connectionError code =>
      rcases hr with ⟨rfl, -⟩ | ⟨pre, last, dbg, rfl, -, hpre, -, -, -, hg⟩
      · cases hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact Or.inl (pre_ok hpre hf)
        · simp only [List.mem_singleton] at hf; subst hf; exact Or.inl ⟨_, hg⟩
    | streamAndConnectionError s a b =>
      obtain ⟨pre, last, dbg, rfl, -, hpre, -, -, hg⟩ := hr
      rcases List.mem_append.mp hf with hf | hf
      · exact Or.inl (pre_ok hpre hf)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · exact Or.inr ⟨s, a, rfl⟩
        · exact Or.inl ⟨_, hg⟩
  cases h with
  | magicValid => intro f hf; cases hf
  | magicInvalid _ _ _ _ _ hr => exact resp hr
  | recv _ _ _ _ _ hr => exact resp hr
  | send hv =>
    intro f hf
    simp only [Event.sentFrames, List.mem_singleton] at hf
    subst hf
    exact Or.inl ⟨_, hv⟩
  | eofSettings _ _ _ hr => exact resp hr
  | _ => intro f hf; cases hf

theorem frames_valid (run : Conn.Run) : ∀ n, ∀ f ∈ frames run n,
    (∃ d, SendValid d f) ∨ ∃ s code, f = .rstStream s code
  | 0 => fun _ h => by cases h
  | n + 1 => fun f h => by
    rcases List.mem_append.mp h with h | h
    · exact frames_valid run n f h
    · exact step_frames_valid (run.step n) f h

/-- §6.7: PING data is 8 octets. -/
theorem sendValid_ping {c : Conn} {a : Bool} {d : Bytes} (h : SendValid c (.ping a d)) :
    d.length = 8 := by
  have h1 := h.1
  unfold sendViolations at h1
  simp only [List.append_eq_nil_iff] at h1
  obtain ⟨-, h11⟩ := h1
  simp at h11
  exact h11.1

/-- §6.5: a SETTINGS acknowledgement is empty. -/
theorem sendValid_settingsAck {c : Conn} {ps : List Setting} (h : SendValid c (.settings true ps)) :
    ps = [] := by
  have h1 := h.1
  unfold sendViolations at h1
  simp only [List.append_eq_nil_iff] at h1
  obtain ⟨-, h11⟩ := h1
  simp at h11
  exact h11.1

theorem decode_ping (a : Bool) (d : Bytes) (hd : d.length = 8) :
    ∃ h, parseHeader (encode (.ping a d)) = some (h, (Frame.ping a d).payload) ∧ Conn0 h ∧
      decodeFrame h (Frame.ping a d).payload = some (.ping a d) := by
  have hr : (Frame.ping a d).header.inRange = true := by
    cases a <;> simp [Frame.header, FrameHeader.inRange, Frame.payload, hd, Frame.frameType,
      FrameType.toNat, Frame.flagBits, flagIf, flagAck, Frame.streamId, maxStreamId]
  refine ⟨(Frame.ping a d).header, Http2.Properties.parseHeader_encodeHeader _ hr rfl _, ?_, ?_⟩
  · exact ⟨rfl, Or.inr rfl⟩
  · cases a <;> simp [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.frameType, FrameType.toNat, FrameType.ofNat, Frame.payload, hd, Frame.flagBits, flagIf,
      flagAck, FrameHeader.ack, bit]

theorem settings_payload_length (ps : List Setting) :
    (Frame.settings false ps).payload.length = 6 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [Frame.payload, List.flatMap_cons, List.length_append,
      Http2.Properties.length_beBytes, List.length_cons] at ih ⊢
    rw [ih]
    omega

theorem decode_settings (ack : Bool) (ps : List Setting)
    (hl : (Frame.settings ack ps).payload.length < 2 ^ 24) (hack : ack = true → ps = []) :
    ∃ h ps', parseHeader (encode (.settings ack ps)) = some (h, (Frame.settings ack ps).payload) ∧
      Conn0 h ∧ decodeFrame h (Frame.settings ack ps).payload = some (.settings ack ps') := by
  have hr : (Frame.settings ack ps).header.inRange = true := by
    cases ack <;> simp [Frame.header, FrameHeader.inRange, Frame.frameType, FrameType.toNat,
      Frame.flagBits, flagIf, flagAck, Frame.streamId, maxStreamId] <;> omega
  refine ⟨(Frame.settings ack ps).header, decodeSettings (Frame.settings ack ps).payload,
    Http2.Properties.parseHeader_encodeHeader _ hr rfl _,
    ⟨rfl, Or.inl rfl⟩, ?_⟩
  cases ack with
  | false =>
    have h6 := settings_payload_length ps
    simp [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.frameType, FrameType.toNat, FrameType.ofNat, Frame.flagBits, flagIf,
      FrameHeader.ack, bit, h6]
  | true =>
    obtain rfl := hack rfl
    simp [decodeFrame, structurallyValid, structuralViolations, decodeBody, Frame.header,
      Frame.frameType, FrameType.toNat, FrameType.ofNat, Frame.flagBits, flagIf, flagAck,
      FrameHeader.ack, bit, Frame.payload]

/-! ## Liveness -/

theorem Role.peer_peer (r : Role) : r.peer.peer = r := by cases r <;> rfl

theorem ping_transfer {a b : Conn.Run} {bb : b.Buffer} (hc : Carries a b bb)
    (hrole : b.role = a.role.peer) (hpr : b.ReadsPromptly bb) (ack : Bool) (d : Bytes) (n : Nat) :
    ∃ i, a.sent (fun f => f == .ping ack d) n ≤ b.received (fun f => f == .ping ack d) i := by
  apply transfer hc hrole hpr
  intro g ⟨m, hm⟩ hq
  have hg : g = .ping ack d := by simpa using hq
  subst hg
  have hd : d.length = 8 := by
    rcases frames_valid a m _ hm with ⟨c, hv⟩ | ⟨s, code, he⟩
    · exact sendValid_ping hv
    · cases he
  obtain ⟨h, hp, h0, hdec⟩ := decode_ping ack d hd
  exact ⟨h, _, hp, h0, hdec, by simp⟩

/-- Liveness, §6.7: "Receivers of a PING frame that does not include an ACK
flag MUST send a PING frame with the ACK flag set in response, with an
identical frame payload." Over a connection both ways (`Carries`), with a
peer that sends every reply it owes (`RepliesSent`) and both endpoints
reading promptly (§5.2.2), every PING an endpoint sends is answered: for
each payload, the PING ACKs it receives with that payload catch up with the
PINGs it sent with it. -/
theorem ping_answered {a b : Conn.Run} {ba : a.Buffer} {bb : b.Buffer}
    (hab : Carries a b bb) (hba : Carries b a ba) (hrole : b.role = a.role.peer)
    (hb : b.RepliesSent) (hpa : a.ReadsPromptly ba) (hpb : b.ReadsPromptly bb)
    (d : Bytes) (n : Nat) :
    ∃ j, a.sent (fun f => f == .ping false d) n ≤ a.received (fun f => f == .ping true d) j := by
  have hrole' : a.role = b.role.peer := by rw [hrole, Role.peer_peer]
  obtain ⟨i, hi⟩ := ping_transfer hab hrole hpb false d n
  obtain ⟨j, hj⟩ := hb.2 d i
  obtain ⟨k, hk⟩ := ping_transfer hba hrole' hpa true d j
  exact ⟨k, Nat.le_trans hi (Nat.le_trans hj hk)⟩

/-- Liveness, §6.5.3: "Once all values have been processed, the recipient
MUST immediately emit a SETTINGS frame with the ACK flag set." Over a
connection both ways, with a peer that sends every reply it owes and both
endpoints reading promptly, every SETTINGS frame an endpoint sends is
acknowledged: the acknowledgements it receives catch up with the SETTINGS
frames it sent. -/
theorem settings_acknowledged {a b : Conn.Run} {ba : a.Buffer} {bb : b.Buffer}
    (hab : Carries a b bb) (hba : Carries b a ba) (hrole : b.role = a.role.peer)
    (hb : b.RepliesSent) (hpa : a.ReadsPromptly ba) (hpb : b.ReadsPromptly bb) (n : Nat) :
    ∃ j, a.sent Frame.owesSettingsAck n ≤ a.received Frame.isSettingsAck j := by
  have hrole' : a.role = b.role.peer := by rw [hrole, Role.peer_peer]
  obtain ⟨i, hi⟩ : ∃ i, a.sent Frame.owesSettingsAck n ≤ b.received Frame.owesSettingsAck i := by
    apply transfer hab hrole hpb
    intro g ⟨m, hm⟩ hq
    obtain ⟨ps, rfl⟩ : ∃ ps, g = .settings false ps := by
      cases g with
      | settings ack ps =>
        cases ack with
        | false => exact ⟨ps, rfl⟩
        | true => simp [Frame.owesSettingsAck] at hq
      | _ => simp [Frame.owesSettingsAck] at hq
    obtain ⟨h, ps', hp, h0, hdec⟩ := decode_settings false ps (frames_payload a m _ hm)
      (fun h => by cases h)
    exact ⟨h, _, hp, h0, hdec, rfl⟩
  obtain ⟨j, hj⟩ := hb.1 i
  obtain ⟨k, hk⟩ : ∃ k, b.sent Frame.isSettingsAck j ≤ a.received Frame.isSettingsAck k := by
    apply transfer hba hrole' hpa
    intro g ⟨m, hm⟩ hq
    obtain ⟨ps, rfl⟩ : ∃ ps, g = .settings true ps := by
      cases g with
      | settings ack ps =>
        cases ack with
        | true => exact ⟨ps, rfl⟩
        | false => simp [Frame.isSettingsAck] at hq
      | _ => simp [Frame.isSettingsAck] at hq
    have hps : ps = [] := by
      rcases frames_valid b m _ hm with ⟨c, hv⟩ | ⟨s, code, he⟩
      · exact sendValid_settingsAck hv
      · cases he
    obtain ⟨h, ps', hp, h0, hdec⟩ := decode_settings true ps (frames_payload b m _ hm)
      (fun _ => hps)
    exact ⟨h, _, hp, h0, hdec, rfl⟩
  exact ⟨k, Nat.le_trans hi (Nat.le_trans hj hk)⟩

/-! ## The premises can hold -/

/-- A receive buffer into which each octet arrives just before it is read. -/
def jitBuffer (run : Conn.Run) : run.Buffer where
  arrived i := run.readBefore (i + 1)
  grows i := ⟨(run.event (i + 1)).readOctets, rfl⟩
  readArrived _ := List.prefix_refl _

/-- §5.2.2: an endless run reads promptly from such a buffer. -/
theorem jit_promptly (run : Conn.Run) : run.ReadsPromptly (jitBuffer run) := by
  intro i hav
  refine ⟨i, Nat.le_refl _, ?_⟩
  intro hr
  have hu : (jitBuffer run).unread i = [] := by
    show (run.readBefore (i + 1)).drop (run.readBefore i).length = []
    simp [Conn.Run.readBefore, hr]
  rcases hav with ⟨-, h⟩ | ⟨-, h⟩
  · rw [hu] at h; exact absurd h (by decide)
  · rw [hu] at h; exact absurd h (by decide)

theorem readBefore_stable (run : Conn.Run) (K : Nat) (hK : ∀ k, K ≤ k → (run.event k).readOctets = []) :
    ∀ m, run.readBefore (K + m) = run.readBefore K
  | 0 => rfl
  | m + 1 => by
    show run.readBefore (K + m) ++ (run.event (K + m)).readOctets = _
    rw [hK _ (by omega), List.append_nil, readBefore_stable run K hK m]

theorem frames_stable (run : Conn.Run) (K : Nat) (hK : ∀ k, K ≤ k → (run.event k).sentFrames = []) :
    ∀ m, frames run (K + m) = frames run K
  | 0 => rfl
  | m + 1 => by
    show frames run (K + m) ++ (run.event (K + m)).sentFrames = _
    rw [hK _ (by omega), List.append_nil, frames_stable run K hK m]

/-- Joined both ways by just-in-time buffers, two endless runs are connected
(`Carries`) when what each reads, in the end, is what the other writes, in
the end. -/
theorem carries_jit {a b : Conn.Run} (Ka Kb : Nat)
    (hKa : ∀ k, Ka ≤ k → (a.event k).sentFrames = [])
    (hKb : ∀ k, Kb ≤ k → (b.event k).readOctets = [])
    (heq : b.readBefore Kb = written a Ka) : Carries a b (jitBuffer b) where
  inOrder i := by
    refine ⟨Ka, ?_⟩
    show b.readBefore (i + 1) <+: written a Ka
    rw [← heq]
    by_cases h : i + 1 ≤ Kb
    · exact readBefore_mono b h
    · have := readBefore_stable b Kb hKb (i + 1 - Kb)
      rw [show Kb + (i + 1 - Kb) = i + 1 by omega] at this
      rw [this]
      exact List.prefix_refl _
  fair n := by
    refine ⟨Kb, ?_⟩
    show written a n <+: b.readBefore (Kb + 1)
    rw [readBefore_stable b Kb hKb 1, heq]
    by_cases h : n ≤ Ka
    · exact written_mono a h
    · have := frames_stable a Ka hKa (n - Ka)
      rw [show Ka + (n - Ka) = n by omega] at this
      simp [written, this]

section Witness

open Http2.Properties.RunWitness

/-- A server that sends a PING to the client of `RunWitness`. It reads the
client magic, sends its SETTINGS and a PING, receives and acknowledges the
client's SETTINGS, and receives the acknowledgement of its own and the PING
reply. -/
def t0 : Conn := Conn.init .server L0
def t1 : Conn := { t0 with magicReceived := true }
def t2 : Conn := t1.afterSend fSettings
def t3 : Conn := t2.afterSend fPing
def t4 : Conn := recvState t3 fSettings
def t5 : Conn := t4.afterSend fAck
def t6 : Conn := recvState t5 fAck
def t7 : Conn := recvState t6 fPong

theorem tstep0 : Conn.Step env0 t0 (.magic clientMagic []) t1 := .magicValid rfl rfl
theorem tstep1 : Conn.Step env0 t1 (.send fSettings) t2 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fSettings, Frame.fragment]⟩
theorem tstep2 : Conn.Step env0 t2 (.send fPing) t3 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fPing, Frame.fragment]⟩
theorem tstep3 : Conn.Step env0 t3 (.recv (encode fSettings) (.accept fSettings) []) t4 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))
theorem tstep4 : Conn.Step env0 t4 (.send fAck) t5 :=
  .send ⟨by decide +kernel, by simp [SendCompressionValid, fAck, Frame.fragment]⟩
theorem tstep5 : Conn.Step env0 t5 (.recv (encode fAck) (.accept fAck) []) t6 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))
theorem tstep6 : Conn.Step env0 t6 (.recv (encode fPong) (.accept fPong) []) t7 :=
  recv_step (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    (receiveAllowed_accept_of (by decide +kernel))

def tstate : Nat → Conn
  | 0 => t0
  | 1 => t1
  | 2 => t2
  | 3 => t3
  | 4 => t4
  | 5 => t5
  | 6 => t6
  | _ => t7

def tevent : Nat → Event
  | 0 => .magic clientMagic []
  | 1 => .send fSettings
  | 2 => .send fPing
  | 3 => .recv (encode fSettings) (.accept fSettings) []
  | 4 => .send fAck
  | 5 => .recv (encode fAck) (.accept fAck) []
  | 6 => .recv (encode fPong) (.accept fPong) []
  | _ => .peerSaw 0

def server : Conn.Run where
  role := .server
  limits := L0
  state := tstate
  event := tevent
  env := fun _ => env0
  start := rfl
  step := fun i => match i with
    | 0 => tstep0
    | 1 => tstep1
    | 2 => tstep2
    | 3 => tstep3
    | 4 => tstep4
    | 5 => tstep5
    | 6 => tstep6
    | _ + 7 => idle_step t7 (by decide +kernel) (by decide +kernel)

theorem tevent_late (k : Nat) (hk : 7 ≤ k) : tevent k = .peerSaw 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 7 := ⟨k - 7, by omega⟩
  rfl

theorem event_late' (k : Nat) (hk : 6 ≤ k) : run.event k = .peerSaw 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 6 := ⟨k - 6, by omega⟩
  rfl

theorem server_to_client : Carries server run (jitBuffer run) :=
  carries_jit 7 6 (fun k hk => by show (tevent k).sentFrames = []; rw [tevent_late k hk]; rfl)
    (fun k hk => by rw [event_late' k hk]; rfl) (by decide +kernel)

theorem client_to_server : Carries run server (jitBuffer server) :=
  carries_jit 6 7 (fun k hk => by rw [event_late' k hk]; rfl)
    (fun k hk => by show (tevent k).readOctets = []; rw [tevent_late k hk]; rfl) (by decide +kernel)

/-- The liveness premises hold for two runs joined by a connection: the
server sends a PING, the client of `RunWitness` replies to every request it
owes, both read promptly. The server's PING is answered: it sent one and
received one PING ACK with the same data. -/
theorem live_witness :
    Carries server run (jitBuffer run) ∧ Carries run server (jitBuffer server) ∧
      run.role = server.role.peer ∧ run.RepliesSent ∧ server.ReadsPromptly (jitBuffer server) ∧
      run.ReadsPromptly (jitBuffer run) ∧
      server.sent (fun f => f == .ping false pingData) 7 = 1 ∧
      server.received (fun f => f == .ping true pingData) 7 = 1 ∧
      server.sent Frame.owesSettingsAck 7 = 1 ∧ server.received Frame.isSettingsAck 7 = 1 :=
  ⟨server_to_client, client_to_server, rfl, run_repliesSent, jit_promptly _, jit_promptly _,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The liveness theorem applied to the witness: every PING the server sends
is answered. -/
example (n : Nat) :
    ∃ j, server.sent (fun f => f == .ping false pingData) n ≤
      server.received (fun f => f == .ping true pingData) j :=
  ping_answered server_to_client client_to_server rfl run_repliesSent (jit_promptly _)
    (jit_promptly _) pingData n

end Witness

end Http2.Properties.Liveness
