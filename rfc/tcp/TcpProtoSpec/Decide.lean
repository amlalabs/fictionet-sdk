import TcpProtoSpec

/-!
# Deciding the TCP rules on a concrete log

`Decidable` instances for the rules of `TcpProtoSpec`, so that a rule applied
to a concrete log is proved or refuted by evaluation (`decide +kernel`).
Each instance is the rule itself: where a rule's statement holds a `match`
or a quantifier over an option that instance search cannot see through, the
instance restates it in a form that is definitionally the same, which the
kernel checks.
-/

namespace TcpProtoSpec.Decide

open TcpProtoSpec

deriving instance DecidableEq for Except

/-- A bounded quantifier over a list's members is decided member by member.
For element types with a finite but huge enumeration (`UInt32`), this keeps
instance search from deciding `∀ y ∈ l, P y` by enumerating every value. -/
instance (priority := high) decForallMem {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    Decidable (∀ x, x ∈ l → P x) :=
  List.decidableBAll P l

instance (priority := high) decForallSome {α : Type} (o : Option α) (P : α → Prop)
    [DecidablePred P] : Decidable (∀ w, o = some w → P w) :=
  match o with
  | none => isTrue (fun _ h => by cases h)
  | some v => if h : P v then isTrue (fun w hw => by cases hw; exact h)
    else isFalse (fun hall => h (hall v rfl))

instance (priority := high) decExistsSome {α : Type} (o : Option α) (P : α → Prop)
    [DecidablePred P] : Decidable (∃ w, o = some w ∧ P w) :=
  match o with
  | none => isFalse (fun ⟨_, h, _⟩ => by cases h)
  | some v => if h : P v then isTrue ⟨v, rfl, h⟩
    else isFalse (fun ⟨w, hw, hp⟩ => by cases hw; exact h hp)

instance decOptionElim {α : Type} (o : Option α) (B : Prop) (A : α → Prop) [Decidable B]
    [DecidablePred A] : Decidable (Option.elim o B A) :=
  match o with
  | none => (inferInstance : Decidable B)
  | some v => (inferInstance : Decidable (A v))

instance decExistsSent (e : Event) : Decidable (∃ x, e = .sent x) :=
  match e with
  | .sent x => isTrue ⟨x, rfl⟩
  | .received _ | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _
  | .pathProbeRequested _ _ _ | .closeRequested _ | .closed _ _ => isFalse (fun ⟨_, h⟩ => by cases h)

instance decExistsClosed (e : Event) (c : CloseCause) : Decidable (∃ t, e = .closed t c) :=
  match e with
  | .closed t c' => if h : c' = c then isTrue ⟨t, by rw [h]⟩
    else isFalse (fun ⟨_, h'⟩ => by cases h'; exact h rfl)
  | .sent _ | .received _ | .cwndReduced _ | .pathMtuReduced _ _ | .pathMtuConfirmed _ _
  | .pathProbeRequested _ _ _ | .closeRequested _ => isFalse (fun ⟨_, h⟩ => by cases h)

instance (v : IpVersion) (s : Segment) (m : Nat) : Decidable (SendMss v s m) := by
  unfold SendMss
  split <;> infer_instance

instance {α : Type} [DecidableEq α] (vs : List α) (c : Option α) : Decidable (OptionChoice vs c) :=
  inferInstanceAs (Decidable (Option.elim c (vs = []) (· ∈ vs)))

instance (n : Bool) (s : Segment) (v : Option UInt32) : Decidable (PawsTsInput n s v) := by
  unfold PawsTsInput
  infer_instance

instance (a : Agreed) (tr : List Event) (y : UInt32) : Decidable (OrigInWindow a tr y) :=
  inferInstanceAs (Decidable (∃ h ∈ sentOctets a tr, h.seq = y ∧ h.originalInWindow = true))

instance (a : Agreed) (tr : List Event) (n : UInt32) : Decidable (RcvNxtOk a tr n) := by
  unfold RcvNxtOk
  split <;> infer_instance

instance (overlap rightEdge : Bool) (rw : RcvWindow) (s : Segment) (b : Bool) :
    Decidable (InWindowOkFlags overlap rightEdge rw s b) := by
  unfold InWindowOkFlags
  infer_instance

instance (rw : RcvWindow) (s : Segment) (b : Bool) : Decidable (InWindowOk rw s b) :=
  inferInstanceAs (Decidable (InWindowOkFlags false false rw s b))

instance (cfg : LocalConfig) (rw : RcvWindow) (s : Segment) (b : Bool) :
    Decidable (InWindowOkWith cfg rw s b) :=
  inferInstanceAs (Decidable (InWindowOkFlags cfg.acceptWindowOverlap cfg.acceptRightEdgeEmpty rw s b))

instance (v : IpVersion) (r : Nat) (tr : List Event) (a : Agreed) : Decidable (AgreedOk v r tr a) := by
  unfold AgreedOk
  infer_instance

instance (sendMss mmsS ipOptionSize : Nat) (s : Segment) :
    Decidable (SegmentSizeOk sendMss mmsS ipOptionSize s) := by
  unfold SegmentSizeOk
  infer_instance

instance (net : Network) (seg : Segment) (bs : Bytes) : Decidable (Encodes net seg bs) := by
  unfold Encodes
  infer_instance

instance (a : Agreed) (p : List Event) (s : Segment) (r : Reply) : Decidable (ReplyOk a p s r) := by
  cases r <;> dsimp only [ReplyOk] <;> infer_instance

instance (a : Agreed) (p : List Event) (t : Nat) (c : CloseCause) : Decidable (CloseOk a p t c) := by
  cases c <;> dsimp only [CloseOk] <;> infer_instance

instance (a : Agreed) (p : List Event) (x : Rx) : Decidable (InvalidateOk a p x) := by
  unfold InvalidateOk
  split <;> infer_instance

instance (a : Agreed) (p : List Event) (x : Rx) : Decidable (ReceiveQueueOk a p x) := by
  unfold ReceiveQueueOk
  split <;> infer_instance

instance (net : Network) (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) :
    Decidable (RttmOk net cfg a p x) := by
  unfold RttmOk
  split <;> infer_instance

instance (cfg : LocalConfig) (throttled : Bool) (act : RxAction) :
    Decidable (ChallengeOk cfg throttled act) := by
  unfold ChallengeOk
  infer_instance

instance (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) (act : RxAction) :
    Decidable (SyncedActionOk cfg a p x act) := by
  unfold SyncedActionOk
  infer_instance

instance (x : Rx) : Decidable (twReopenOk x) := by
  unfold twReopenOk
  infer_instance

instance {net : TcpProtoSpec.Network} (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Rx) : Decidable (ActionOk net cfg a p x) := by
  unfold ActionOk
  split <;> (try split) <;> infer_instance

instance (cfg : LocalConfig) (a : Agreed) (p : List Event) (x : Tx) :
    Decidable (PathMtuSendOk cfg a p x) := by
  unfold PathMtuSendOk
  cases x.pathProbeLimit <;> infer_instance

instance (a : Agreed) (p : List Event) (y : UInt32) : Decidable (FinWindowOk a p y) := by
  unfold FinWindowOk
  cases peerAckWindow a p <;> infer_instance

instance (a : Agreed) (p : List Event) (s : Segment) : Decidable (DataWindowOk a p s) := by
  unfold DataWindowOk
  cases peerAckWindow a p <;> infer_instance

instance (a : Agreed) (p : List Event) (s : Segment) : Decidable (OfferedEdgeOk a p s) := by
  unfold OfferedEdgeOk
  have : Decidable (peerAckWindow a p ≠ none) := by
    cases peerAckWindow a p
    · exact isFalse (fun h => h rfl)
    · exact isTrue nofun
  cases maxOfferedEdge a p <;> infer_instance

instance (a : Agreed) (p : List Event) (s : Segment) : Decidable (SendSequenceOk a p s) := by
  unfold SendSequenceOk
  exact inferInstanceAs (Decidable (if keepAliveForm (sndState a p) s then True else
    s.header.flags.rst = false →
    (s.header.flags.syn = true → s.header.flags.fin = false) ∧
    (∀ i < s.data.length,
      (Option.elim ((sentOctets a p).find? (fun h => h.seq == s.firstDataSeq + UInt32.ofNat i))
        ((sndState a p).iss = none ∨
          inRange32 (sndState a p).nxt s.data.length (s.firstDataSeq + UInt32.ofNat i) = true)
        (fun h => s.data.getD i 0 = h.value)) ∧
      (∀ f, ourFinSeq p = some f → lt32 (s.firstDataSeq + UInt32.ofNat i) f = true)) ∧
    (s.header.flags.fin = true →
      Option.elim (ourFinSeq p) (le32 (sndState a p).nxt (finSeqOf s) = true)
        (fun f => finSeqOf s = f))))


/-- RFC 7323 §3.2 on crossed SYNs: a TSopt only in the peer's SYN,ACK lets
Timestamps go on or stay off; a TSopt in the peer's initial SYN fixes them on. -/
example :
    AgreedOk .v4 0 (exCrossOpen ++ [.received exCrossResponse]) exCrossAgreed ∧
      AgreedOk .v4 0 (exCrossOpen ++ [.received exCrossResponse]) { exCrossAgreed with tsOk := false } ∧
      AgreedOk .v4 0 (exCrossStampedOpen ++ [.received exCrossResponse]) exCrossAgreed ∧
      ¬AgreedOk .v4 0 (exCrossStampedOpen ++ [.received exCrossResponse])
        { exCrossAgreed with tsOk := false } := by
  decide +kernel

end TcpProtoSpec.Decide
