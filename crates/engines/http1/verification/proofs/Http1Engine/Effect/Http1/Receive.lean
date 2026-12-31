module
public import Http1Engine.Effect.Http1.Readable
public import Http1Engine.Effect.Http1.MessageReady
public import Http1Engine.Effect.Http1.Discard
public import Http1Engine.Effect.Http1.ReleaseSegment
import all FictionetEngineHttp1.Groups.rules_Http1_receive
@[expose] public section

/-! # Effect lemma for `rules.Http1.receive` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok)

namespace Http1EngineRuns

set_option autoImplicit false

section ReceiveEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact branch relation for `rules.Http1.receive`. -/
inductive ReceiveRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notReadable
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok false)
      (hres : res = (false, s))
  | readHead
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Head)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok res)
  | readBody
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (rd : Receiving) (hr : s.read = .Body rd) (hca : s.carry = none)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok res)
  | receiveData
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (rd : Receiving) (sp : fictionet_codec.parse.Span)
      (hr : s.read = .Body rd) (hca : s.carry = some sp)
      (hrd : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok res)
  | pausedEos
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Paused)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok res)
  | discardEos
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Discard) (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok res)
  | discardUnread
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Discard) (held : Held B) (hseg : s.segment = some held)
      (hun : rules.Http1.unread aR aM cB hH kK cC s = ok true)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hdisc : rules.Http1.discard aR aM cB hH kK cC s = ok s1)
      (hres : res = (true, s1))
  | discardRelease
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Discard) (held : Held B) (hseg : s.segment = some held)
      (hun : rules.Http1.unread aR aM cB hH kK cC s = ok false)
      (hrel : rules.Http1.release_segment aR aM cB hH kK cC s true = ok res)
  | endedRelease
      (hbr : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (hr : s.read = .Ended)
      (hrel : rules.Http1.release_segment aR aM cB hH kK cC s true = ok res)

/-- Exact two-way effect lemma for `rules.Http1.receive`. -/
theorem receive_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.receive aR aM cB hH kK cC s = ok res ↔
    ReceiveRun aR aM cB hH kK cC s res := by
  constructor
  · intro h
    unfold rules.Http1.receive at h
    ok_simp h; obtain ⟨br, hbr, h⟩ := h
    cases br with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h; exact .notReadable hbr h.symm
    | true =>
      simp only [↓reduceIte] at h
      cases hread : s.read with
      | Head => rw [hread] at h; exact .readHead hbr hread h
      | Body rd =>
        rw [hread] at h; dsimp only at h
        cases hca : s.carry with
        | none => rw [hca] at h; exact .readBody hbr rd hread hca h
        | some sp => rw [hca] at h; exact .receiveData hbr rd sp hread hca h
      | Paused => rw [hread] at h; exact .pausedEos hbr hread h
      | Discard =>
        rw [hread] at h; dsimp only at h
        cases hseg : s.segment with
        | none =>
          rw [hseg] at h; simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h
          exact .discardEos hbr hread hseg h
        | some held =>
          rw [hseg] at h
          simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at h
          ok_simp h; obtain ⟨bu, hun, h⟩ := h
          cases bu with
          | true =>
            simp only [↓reduceIte] at h; ok_simp h; obtain ⟨s1, hdisc, hres⟩ := h
            exact .discardUnread hbr hread held hseg hun s1 hdisc hres.symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            exact .discardRelease hbr hread held hseg hun h
      | Ended => rw [hread] at h; exact .endedRelease hbr hread h
  · intro h
    unfold rules.Http1.receive
    cases h with
    | notReadable hbr hres => rw [hbr]; simp [hres]
    | readHead hbr hr hrm => rw [hbr]; simp only [bind_ok, ↓reduceIte, hr]; exact hrm
    | readBody hbr rd hr hca hrm => rw [hbr]; simp only [bind_ok, ↓reduceIte, hr, hca]; exact hrm
    | receiveData hbr rd sp hr hca hrd => rw [hbr]; simp only [bind_ok, ↓reduceIte, hr, hca]; exact hrd
    | pausedEos hbr hr heos => rw [hbr]; simp only [bind_ok, ↓reduceIte, hr]; exact heos
    | discardEos hbr hr hseg heos =>
      rw [hbr]; simp only [bind_ok, ↓reduceIte, hr, hseg, core.option.Option.is_none, Option.isNone_none]
      exact heos
    | discardUnread hbr hr held hseg hun s1 hdisc hres =>
      rw [hbr]
      simp only [bind_ok, ↓reduceIte, hr, hseg, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true]
      rw [hun]; simp only [bind_ok, ↓reduceIte]; rw [hdisc]; simp [hres]
    | discardRelease hbr hr held hseg hun hrel =>
      rw [hbr]
      simp only [bind_ok, ↓reduceIte, hr, hseg, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true]
      rw [hun]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact hrel
    | endedRelease hbr hr hrel => rw [hbr]; simp only [bind_ok, ↓reduceIte, hr]; exact hrel

/-- Unified outcome of `rules.Http1.receive`. -/
inductive ReceiveOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (b : Bool) : Prop where
  | noop (ready : rules.Http1.readable aR aM cB hH kK cC s = ok false) (eq : s' = s)
  | readHead (hr : s.read = .Head) (ready : rules.Http1.readable aR aM cB hH kK cC s = ok true) (hroom : s.user.len.val + 6 ≤ USER.val)
      (hmr : rules.Http1.message_ready aR aM cB hH kK cC s = ok true)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s'))
  | readBody (rd : Receiving) (hr : s.read = .Body rd) (hca : s.carry = none)
      (hroom : s.user.len.val + 6 ≤ USER.val)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s'))
  | receiveData (rd : Receiving) (hr : s.read = .Body rd) (hca : s.carry ≠ none)
      (hroom : s.user.len.val + 6 ≤ USER.val)
      (hrd : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s'))
  | pausedEos (hr : s.read = .Paused) (hroom : s.user.len.val + 6 ≤ USER.val)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | discardEos (hr : s.read = .Discard) (hseg : s.segment = none)
      (hroom : s.user.len.val + 6 ≤ USER.val)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | discardDrop (hr : s.read = .Discard) (seg' : Option (Held B))
      (hseg_b : ∀ held', seg' = some held' → ∃ held, s.segment = some held ∧ held'.bytes = held.bytes)
      (core : SameCore { s with segment := seg', carry := none,
                                reading := { s.reading with again := false } } s')
      (user : s'.user = s.user)
  | released (hr : s.read = .Discard ∨ s.read = .Ended) (hrel : ReleaseSegmentOutcome s s')

theorem receive_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ReceiveOutcome aR aM cB hH kK cC s s' b := by
  cases (receive_iff aR aM cB hH kK cC s (b, s')).mp h with
  | notReadable off hres => simp only [Prod.mk.injEq] at hres; exact .noop off hres.2
  | readHead hbr hr hrm =>
    exact .readHead hr hbr (readable_room aR aM cB hH kK cC s hbr)
      (readable_head_message_ready aR aM cB hH kK cC s hr hbr) hrm
  | readBody hbr rd hr hca hrm =>
    exact .readBody rd hr hca (readable_room aR aM cB hH kK cC s hbr) hrm
  | receiveData hbr rd _ hr hca hrd =>
    exact .receiveData rd hr (by rw [hca]; simp) (readable_room aR aM cB hH kK cC s hbr) hrd
  | pausedEos hbr hr heos =>
    exact .pausedEos hr (readable_room aR aM cB hH kK cC s hbr) heos
  | discardEos hbr hr hseg heos =>
    exact .discardEos hr hseg (readable_room aR aM cB hH kK cC s hbr) heos
  | discardUnread _ hr _ _ _ s1 hdisc hres =>
    simp only [Prod.mk.injEq] at hres; obtain ⟨-, rfl⟩ := hres
    obtain ⟨seg', hseg_b, sc, hu⟩ := discard_effect aR aM cB hH kK cC s s' hdisc
    exact .discardDrop hr seg' hseg_b sc hu
  | discardRelease _ hr _ _ _ hrel =>
    exact .released (Or.inl hr) (http1_release_segment_effect aR aM cB hH kK cC s s' true b hrel)
  | endedRelease _ hr hrel =>
    exact .released (Or.inr hr) (http1_release_segment_effect aR aM cB hH kK cC s s' true b hrel)

/-- Outcome of `rules.Http1.receive` on a server state. -/
inductive ReceiveServerOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (b : Bool) : Prop where
  | noop (ready : rules.Http1.readable aR aM cB hH kK cC s = ok false) (eq : s' = s)
  | readHead (hr : s.read = .Head) (ready : rules.Http1.readable aR aM cB hH kK cC s = ok true)
      (free : s.user.len.val + 6 ≤ USER.val)
      (hfull : ∀ held len, s.segment = some held →
        fictionet_core.byte_stream.octets.Octets.len aR held.bytes = ok len →
        ¬ (held.at ≥ len) → s.reading.started = false → connection.Rules.full s.rules = ok false)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s'))
  | readBody (rd : Receiving) (hr : s.read = .Body rd)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s'))
  | receiveData (rd : Receiving) (hr : s.read = .Body rd)
      (hrd : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s'))
  | pausedEos (hr : s.read = .Paused)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | discardEos (hr : s.read = .Discard) (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | discardDrop (hr : s.read = .Discard) (seg' : Option (Held B))
      (hseg_b : ∀ held', seg' = some held' → ∃ held, s.segment = some held ∧ held'.bytes = held.bytes)
      (core : SameCore { s with segment := seg', carry := none, reading := { s.reading with again := false } } s')
      (user : s'.user = s.user)
  | released (hr : s.read = .Discard ∨ s.read = .Ended) (hrel : ReleaseSegmentOutcome s s')

theorem receive_server_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (hsrv : s.server = true) (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ReceiveServerOutcome aR aM cB hH kK cC s s' b := by
  cases receive_effect aR aM cB hH kK cC s s' b h with
  | noop off eq => exact .noop off eq
  | readHead hr ready free hmr hrm =>
    exact .readHead hr ready free (fun held len hsg hlen hlt hsf =>
      message_ready_server_full aR aM cB hH kK cC s hsrv held len hsg hlen hlt hsf hmr) hrm
  | readBody rd hr _ _ hrm => exact .readBody rd hr hrm
  | receiveData rd hr _ _ hrd => exact .receiveData rd hr hrd
  | pausedEos hr _ heos => exact .pausedEos hr heos
  | discardEos hr hseg _ heos => exact .discardEos hr hseg heos
  | discardDrop hr seg' hseg_b sc hu => exact .discardDrop hr seg' hseg_b sc hu
  | released hr hrel => exact .released hr hrel

/-- Outcome of `rules.Http1.receive` on a client state. -/
inductive ReceiveClientOutcome (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (b : Bool) : Prop where
  | noop (eq : s' = s)
  | readHead (hr : s.read = .Head)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s'))
  | readBody (rd : Receiving) (hr : s.read = .Body rd)
      (hrm : rules.Http1.read_message aR aM cB hH kK cC s = ok (b, s'))
  | receiveData (rd : Receiving) (hr : s.read = .Body rd)
      (hrd : rules.Http1.receive_data aR aM cB hH kK cC s rd = ok (b, s'))
  | pausedEos (hr : s.read = .Paused)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | discardEos (hr : s.read = .Discard) (hseg : s.segment = none)
      (heos : rules.Http1.end_of_stream aR aM cB hH kK cC s = ok (b, s'))
  | discardDrop (hr : s.read = .Discard) (seg' : Option (Held B))
      (hseg_b : ∀ held', seg' = some held' → ∃ held, s.segment = some held ∧ held'.bytes = held.bytes)
      (core : SameCore { s with segment := seg', carry := none, reading := { s.reading with again := false } } s')
      (user : s'.user = s.user)
  | released (hr : s.read = .Discard ∨ s.read = .Ended) (hrel : ReleaseSegmentOutcome s s')

theorem receive_client_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE) (b : Bool)
    (h : rules.Http1.receive aR aM cB hH kK cC s = ok (b, s')) :
    ReceiveClientOutcome aR aM cB hH kK cC s s' b := by
  cases receive_effect aR aM cB hH kK cC s s' b h with
  | noop _ eq => exact .noop eq
  | readHead hr _ _ _ hrm => exact .readHead hr hrm
  | readBody rd hr _ _ hrm => exact .readBody rd hr hrm
  | receiveData rd hr _ _ hrd => exact .receiveData rd hr hrd
  | pausedEos hr _ heos => exact .pausedEos hr heos
  | discardEos hr hseg _ heos => exact .discardEos hr hseg heos
  | discardDrop hr seg' hseg_b sc hu => exact .discardDrop hr seg' hseg_b sc hu
  | released hr hrel => exact .released hr hrel

end ReceiveEffect

end Http1EngineRuns
