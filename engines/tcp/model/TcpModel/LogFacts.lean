import TcpModel.Wire
import TcpProtoSpec.SendStream

/-! # The RFC log grows at its end

`rfc/tcp` computes everything it says about a log by folding over the log
from its start (`withPrefix`, `prefixes`). The model's logs only grow at
their end, so the proofs need each of those folds one entry further: the
value after `p ++ [e]` from the value after `p` and the entry `e`. Each
lemma here is that step for one of `rfc/tcp`'s own definitions, proved
from the definition itself. -/

namespace TcpModel.LogFacts

open TcpProtoSpec

variable {Message : Type}

/-! ## Prefixes -/

theorem withPrefixAux_concat (acc l : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    withPrefixAux acc (l ++ [e]) = withPrefixAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [withPrefixAux]
  | cons x r ih => simp [withPrefixAux, ih, List.append_assoc]

theorem withPrefix_concat (l : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    withPrefix (l ++ [e]) = withPrefix l ++ [(l, e)] := by
  simpa [withPrefix] using withPrefixAux_concat [] l e

theorem prefixesAux_concat {α : Type} (acc l : List α) (e : α) :
    prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
  induction l generalizing acc with
  | nil => simp [prefixesAux]
  | cons x r ih => simp [prefixesAux, ih, List.append_assoc]

theorem prefixes_concat {α : Type} (l : List α) (e : α) :
    prefixes (l ++ [e]) = prefixes l ++ [(l, e)] := by
  simpa [prefixes] using prefixesAux_concat [] l e

theorem prefixes_nil {α : Type} : prefixes ([] : List α) = [] := rfl

/-! ## The protocol log inside the endpoint log -/

theorem proj_concat (tr : List (Entry Message)) (x : Entry Message) :
    proj (tr ++ [x]) = proj tr ++ x.event?.toList := by
  simp only [proj, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases x.event? <;> rfl

theorem proj_nil : proj ([] : List (Entry Message)) = [] := rfl

theorem rxs_concat (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) : rxs (p ++ [e]) = rxs p ++ e.rx?.toList := by
  simp only [rxs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e.rx? <;> rfl

theorem txs_concat (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) : txs (p ++ [e]) = txs p ++ e.tx?.toList := by
  simp only [txs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e.tx? <;> rfl

theorem peerSyn_concat (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    peerSyn (p ++ [e]) =
      (peerSyn p).or ((e.rx?.toList).find? fun r => r.seg.isSyn && r.d.action == .process) := by
  simp only [peerSyn, rxs_concat, List.find?_append]

/-! ## The folds, one entry further -/

theorem receiveState_concat (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    receiveState a (p ++ [e]) = receiveStep a (receiveState a p) (p, e) := by
  simp [receiveState, withPrefix_concat, List.foldl_append]

theorem sndState_concat (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  simp [sndState, withPrefix_concat, List.foldl_append]

/-- `sentAcks`'s step: the fold's own function, named. -/
def sentAcksStep (a : Agreed) (windows : List (UInt32 × Nat)) (pe : List TcpProtoSpec.Event × TcpProtoSpec.Event) :
    List (UInt32 × Nat) :=
  match pe.2 with
  | .sent t =>
    if t.seg.header.flags.ack && !t.seg.header.flags.rst then
      windows.filterMap (remainingWindow t.seg.header.ack) ++ [(t.seg.header.ack,
        if t.seg.isSyn then t.seg.header.window.toNat
        else t.seg.header.window.toNat * 2 ^ rcvShiftNow a pe.1)]
    else windows
  | .received r =>
    if (peerSyn pe.1).isSome then windows.filterMap (remainingWindow r.d.rcvNxt)
    else windows
  | _ => windows

theorem sentAcks_eq (a : Agreed) (tr : List TcpProtoSpec.Event) :
    sentAcks a tr = (withPrefix tr).foldl (sentAcksStep a) [] := rfl

theorem sentAcks_concat (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    sentAcks a (p ++ [e]) = sentAcksStep a (sentAcks a p) (p, e) := by
  simp [sentAcks_eq, withPrefix_concat, List.foldl_append]

/-- `rcvdData`'s summand for one entry. -/
def rcvdTerm (a : Agreed) (pe : List TcpProtoSpec.Event × TcpProtoSpec.Event) : Nat :=
  match pe.2 with
  | .received r =>
    match receiveState a pe.1, receiveState a (pe.1 ++ [pe.2]) with
    | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
    | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
    | _, none => 0
  | _ => 0

theorem rcvdData_eq (a : Agreed) (p : List TcpProtoSpec.Event) :
    rcvdData a p = ((withPrefix p).map (rcvdTerm a)).sum := rfl

theorem rcvdData_concat (a : Agreed) (p : List TcpProtoSpec.Event) (e : TcpProtoSpec.Event) :
    rcvdData a (p ++ [e]) = rcvdData a p + rcvdTerm a (p, e) := by
  simp [rcvdData_eq, withPrefix_concat]

theorem rcvdData_nil (a : Agreed) : rcvdData a [] = 0 := rfl

/-! ## RECEIVE's octets -/

/-- The octets a log entry adds to what RECEIVE returned. -/
def receivedOf : Entry Message → Bytes
  | .user _ (.receive d) => d
  | _ => []

theorem receivedStream_concat (tr : List (Entry Message)) (x : Entry Message) :
    receivedStream (tr ++ [x]) = receivedStream tr ++ receivedOf x := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]
  congr 1
  cases x with
  | user t c => cases c <;> simp [receivedOf]
  | _ => simp [receivedOf]

theorem receivedStream_nil : receivedStream ([] : List (Entry Message)) = [] := rfl

/-! ## `ReceiveDataOk`, one entry further -/

/-- What `ReceiveDataOk` asks of one entry after the log `pe.1`. -/
def recvBody (a : Agreed) (pe : List (Entry Message) × Entry Message) : Prop :=
  match pe.2 with
  | .user _ (.receive d) =>
    let p := proj pe.1
    let before := (receivedStream pe.1).length
    before + d.length ≤ rcvdData a p ∧
    (d ≠ [] → ∃ ps, peerSyn p = some ps ∧
      ∀ i < d.length, ∃ r ∈ rxs p, r.taken = true ∧ ∃ j < r.seg.data.length,
        r.seg.firstDataSeq + UInt32.ofNat j = ps.seg.header.seq + 1 + UInt32.ofNat (before + i) ∧
        r.seg.data.getD j 0 = d.getD i 0)
  | _ => True

theorem receiveDataOk_iff (a : Agreed) (tr : List (Entry Message)) :
    ReceiveDataOk a tr ↔ ∀ pe ∈ prefixes tr, recvBody a pe := Iff.rfl

theorem receiveDataOk_nil (a : Agreed) : ReceiveDataOk a ([] : List (Entry Message)) := by
  simp [receiveDataOk_iff, prefixes_nil]

theorem receiveDataOk_concat (a : Agreed) (tr : List (Entry Message)) (x : Entry Message) :
    ReceiveDataOk a (tr ++ [x]) ↔ ReceiveDataOk a tr ∧ recvBody a (tr, x) := by
  simp only [receiveDataOk_iff, prefixes_concat, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun pe hpe => h pe (Or.inl hpe), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ pe (hpe | rfl)
    · exact h1 pe hpe
    · exact h2

/-- An entry that is not a RECEIVE. -/
def quiet : Entry Message → Bool
  | .user _ (.receive _) => false
  | _ => true

theorem recvBody_quiet (a : Agreed) (tr : List (Entry Message)) (x : Entry Message)
    (hx : quiet x = true) : recvBody a (tr, x) := by
  unfold recvBody
  split
  · rename_i heq
    simp only at heq
    subst heq
    simp [quiet] at hx
  · trivial

theorem receiveDataOk_quiet (a : Agreed) (tr : List (Entry Message)) (x : Entry Message)
    (h : ReceiveDataOk a tr) (hx : quiet x = true) : ReceiveDataOk a (tr ++ [x]) :=
  (receiveDataOk_concat a tr x).2 ⟨h, recvBody_quiet a tr x hx⟩

theorem receiveDataOk_quiets (a : Agreed) (tr L : List (Entry Message))
    (h : ReceiveDataOk a tr) (hL : ∀ x ∈ L, quiet x = true) : ReceiveDataOk a (tr ++ L) := by
  induction L using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton L x ih =>
    rw [← List.append_assoc]
    exact receiveDataOk_quiet a _ x (ih fun y hy => hL y (List.mem_append_left _ hy))
      (hL x (List.mem_append_right _ (List.mem_singleton_self x)))

end TcpModel.LogFacts
