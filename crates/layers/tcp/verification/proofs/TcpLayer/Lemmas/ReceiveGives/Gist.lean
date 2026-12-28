import RfcFormTcpUniqAnswers
import TcpProtoSpec.SendStream

/-! # What of a log the other end depends on

`gist` keeps of an entry the segment that went out, the segment that was processed, or the octets that a RECEIVE gave, and nothing of
the receiver's decision or of the calls beside it. Two logs with the same gists have the same octets read (`receivedStream_gists`) and
the same number of new octets sent (`sentNew_gists`), whatever each of them says of its own state. -/

open TcpProtoSpec TcpProtoSpec.HostCalls.Uniq
open TcpProtoSpec.SendStream (proj_snoc sentNew_snoc sentOctets_sent sentOctets_received sentOctets_other octetStep)

set_option autoImplicit false

namespace TcpLayerReceiveGives

inductive Gist where
  | sent (s : Segment)
  | came (s : Segment)
  | took (d : Bytes)

def gist {M : Type} : Entry M → Option Gist
  | .sent x _ => if x.seg.header.flags.rst then none else some (.sent x.seg)
  | .received x _ => if x.d.action = .process then some (.came x.seg) else none
  | .user _ (.receive d) => if d = [] then none else some (.took d)
  | _ => none

def gists {M : Type} (l : List (Entry M)) : List Gist := l.filterMap gist

theorem gists_append {M : Type} (l l' : List (Entry M)) : gists (l ++ l') = gists l ++ gists l' := List.filterMap_append

theorem receivedStream_gists {M : Type} (l : List (Entry M)) :
    receivedStream l = (gists l).flatMap fun | .took d => d | _ => [] := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [show receivedStream (e :: l) = receivedStream [e] ++ receivedStream l from SendStream.receivedStream_append [e] l, ih,
      show gists (e :: l) = gists [e] ++ gists l from gists_append [e] l, List.flatMap_append]
    congr 1
    cases e with
    | user t call =>
      cases call with
      | receive d => by_cases none_ : d = [] <;> simp [receivedStream, gists, gist, none_]
      | _ => rfl
    | sent x m => by_cases reset : x.seg.header.flags.rst = true <;> simp [receivedStream, gists, gist, reset]
    | received x m => by_cases process : x.d.action = .process <;> simp [receivedStream, gists, gist, process]
    | _ => rfl

/-- The send variables that the count of new octets needs: ISS, SND.NXT, SND.UNA and whether the SYN was acknowledged. -/
private def core (st : SndState) : SndState := { st with wnd := none, effWnd := 0, maxWnd := 0 }

/-- The same, with the sequence number of each octet that waits for its ACK, and the count. -/
private structure Front where
  st : SndState
  held : List (UInt32 × UInt32)
  new : Nat

private def held (o : SentOctet) : UInt32 × UInt32 := (o.seq, o.keepUntil)

private def holds (s : Segment) (hs : List (UInt32 × UInt32)) (i : Nat) : List (UInt32 × UInt32) :=
  let y := s.firstDataSeq + UInt32.ofNat i
  let e := s.firstDataSeq + UInt32.ofNat s.data.length
  if hs.any (fun h => h.1 == y) then hs.map fun h => if h.1 == y then (h.1, if lt32 h.2 e then e else h.2) else h
  else hs ++ [(y, e)]

private def Front.after (f : Front) : Gist → Front
  | .sent s =>
    if keepAliveForm f.st s then f else
      let e := s.header.seq + UInt32.ofNat s.segLen
      { st := match f.st.iss with
          | none => if s.isSyn then { f.st with iss := some s.header.seq, nxt := e, una := s.header.seq } else f.st
          | some _ => { f.st with nxt := if lt32 f.st.nxt e then e else f.st.nxt }
        held := (List.range s.data.length).foldl (holds s) f.held
        new := f.new + ((List.range s.data.length).filter fun i => !f.held.any (·.1 == s.firstDataSeq + UInt32.ofNat i)).length }
  | .came s =>
    if s.header.flags.ack && f.st.iss.isSome then
      let advances := lt32 f.st.una s.header.ack && le32 s.header.ack f.st.nxt
      let una := if advances then s.header.ack else f.st.una
      { f with
        st := { f.st with una, synAcked := f.st.synAcked || (f.st.iss == some f.st.una && advances) }
        held := if lt32 f.st.una una then f.held.filter fun h => !le32 h.2 una else f.held }
    else f
  | .took _ => f

private def front {M : Type} (a : Agreed) (l : List (Entry M)) : Front where
  st := core (sndState a (proj l))
  held := (sentOctets a (proj l)).map held
  new := sentNew a l

private theorem held_foldl (t : Tx) (inside : Bool) (hs : List SentOctet) (is : List Nat) :
    (is.foldl (octetStep t inside) hs).map held = is.foldl (holds t.seg) (hs.map held) := by
  refine (List.foldl_hom (List.map held) fun hs i => ?_).symm
  unfold holds octetStep
  dsimp only
  rw [List.any_map, show (fun h : UInt32 × UInt32 => h.1 == t.seg.firstDataSeq + UInt32.ofNat i) ∘ held =
    fun o => o.seq == t.seg.firstDataSeq + UInt32.ofNat i from rfl]
  split
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun o _ => ?_
    by_cases same : o.seq = t.seg.firstDataSeq + UInt32.ofNat i <;> simp [held, same]
  · rw [List.map_append]; rfl

private theorem front_sent {M : Type} (a : Agreed) (l : List (Entry M)) (x : Tx) (m : SendMore) :
    front a (l ++ [.sent x m]) = if x.seg.header.flags.rst then front a l else (front a l).after (.sent x.seg) := by
  have same : keepAliveForm (core (sndState a (proj l))) x.seg = keepAliveForm (sndState a (proj l)) x.seg := rfl
  unfold front Front.after
  rw [proj_snoc, sentNew_snoc]
  simp only [Entry.event?, Option.toList_some, sndState_snoc, sentOctets_sent, sndStep, newOctets, streamSend, sentBefore, same]
  by_cases reset : x.seg.header.flags.rst = true
  · simp [reset]
  by_cases alive : keepAliveForm (sndState a (proj l)) x.seg = true
  · simp [reset, alive]
  simp only [reset, alive, Bool.or_false, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_self, ite_true]
  refine congr (congrArg₂ Front.mk ?_ (held_foldl ..)) (by simp [List.any_map, Function.comp_def, held])
  show core _ = match (sndState a (proj l)).iss with | none => _ | some _ => _
  cases iss : (sndState a (proj l)).iss with
  | none => by_cases syn : x.seg.isSyn = true <;> simp [core, iss, syn]
  | some _ => simp [core, iss]

private theorem front_received {M : Type} (a : Agreed) (l : List (Entry M)) (x : Rx) (m : RecvMore) :
    front a (l ++ [.received x m]) = if x.d.action = .process then (front a l).after (.came x.seg) else front a l := by
  unfold front Front.after
  rw [proj_snoc, sentNew_snoc]
  simp only [Entry.event?, Option.toList_some, sentOctets_received, sndState_snoc, sndStep, Nat.add_zero]
  by_cases process : x.d.action = .process
  · by_cases ack : (x.seg.header.flags.ack && (sndState a (proj l)).iss.isSome) = true
    · have ack' : (x.seg.header.flags.ack && (core (sndState a (proj l))).iss.isSome) = true := ack
      simp only [process, beq_self_eq_true, Bool.true_and, ack, ack', ite_true, Front.mk.injEq, and_true]
      refine ⟨rfl, ?_⟩
      by_cases advances : (lt32 (sndState a (proj l)).una x.seg.header.ack && le32 x.seg.header.ack (sndState a (proj l)).nxt) = true <;>
        simp only [core, advances, ite_true, ite_false, Bool.false_eq_true, lt32_irrefl]
      split <;> simp [List.filter_map, Function.comp_def, held]
    · have ack' : ¬ (x.seg.header.flags.ack && (core (sndState a (proj l))).iss.isSome) = true := ack
      simp only [process, beq_self_eq_true, Bool.true_and, ack, ack', ite_true, ite_false, Bool.false_eq_true]
      split <;> simp [lt32_irrefl, core]
  · simp [process, lt32_irrefl]

private theorem front_other {M : Type} (a : Agreed) (l : List (Entry M)) (e : Entry M) (sent : ∀ x, e.event? ≠ some (.sent x))
    (received : ∀ x, e.event? ≠ some (.received x)) : front a (l ++ [e]) = front a l := by
  unfold front
  rw [proj_snoc, sentNew_snoc]
  cases shows : e.event? with
  | none => cases e <;> first | (cases shows; done) | simp
  | some w =>
    rw [Option.toList_some, sndState_snoc, sentOctets_other a _ w (by cases w <;> first | rfl | exact (sent _ shows).elim)
      (by cases w <;> first | rfl | exact (received _ shows).elim)]
    cases w <;> first
      | exact (sent _ shows).elim
      | exact (received _ shows).elim
      | (cases e <;> first | rfl | cases shows)

private theorem front_gists {M : Type} (a : Agreed) (l : List (Entry M)) (shape : ShapeOk l) :
    front a l = (gists l).foldl Front.after { st := core .init, held := [], new := 0 } := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    have ih := ih fun e here => shape e (List.mem_append_left _ here)
    have shape := shape e (List.mem_append_right _ List.mem_cons_self)
    rw [gists_append, List.foldl_append, ← ih]
    cases e with
    | sent x m => rw [front_sent]; by_cases reset : x.seg.header.flags.rst = true <;> simp [gists, gist, reset]
    | received x m => rw [front_received]; by_cases process : x.d.action = .process <;> simp [gists, gist, process]
    | user t call =>
      rw [front_other a l _ (fun x is => by cases call <;> cases is) (fun x is => by cases call <;> cases is)]
      cases call with
      | receive d => by_cases none_ : d = [] <;> simp [gists, gist, none_, Front.after]
      | _ => rfl
    | wire w =>
      rw [front_other a l _ (fun x is => by cases Option.some.inj is; exact shape) (fun x is => by cases Option.some.inj is; exact shape)]
      rfl
    | _ => rw [front_other a l _ (fun x is => by cases is) (fun x is => by cases is)]; rfl

/-- **Logs with the same gists sent the same number of new octets**, whatever was agreed on each. -/
theorem sentNew_gists {M : Type} (a a' : Agreed) {l l' : List (Entry M)} (shape : ShapeOk l) (shape' : ShapeOk l') (same : gists l = gists l') :
    sentNew a l = sentNew a' l' :=
  congrArg Front.new (by rw [front_gists a l shape, same, front_gists a' l' shape'] : front a l = front a' l')

end TcpLayerReceiveGives
