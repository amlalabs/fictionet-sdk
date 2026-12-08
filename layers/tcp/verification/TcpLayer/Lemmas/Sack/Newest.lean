import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard

/-! # The newest segment of the SACK rules across a log step (`TcpLayerTopSackNewest`)

`newestOctet a tr y` (`TcpLayerTopInv`) is `SackState.newest` of RFC 2018 sections 4 and 8 for
the log `tr`: octet `y` belongs to the segment that triggered the next ACK (`sackTrigger`), which
did not advance the Acknowledgment Number. The trigger is read off the last arrival of the log:

* `newestOctet_snoc_nonrx`: an event that is no arrival keeps it (it changes only whether an ACK
  was sent since, which the newest octets do not read);
* `newestOctet_snoc_unprocessed`: an arrival TCP does not process has no newest octets (it is
  not taken, and a trigger of an untaken segment counts as advancing the ACK).

`RowMatchesInc.early_last_newest` holds with no run held (`earlyLastNewest_of_len_zero`) and with
no newest octet at or past RCV.NXT (`earlyLastNewest_of_none`).
-/

open Aeneas Aeneas.Std
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopSackNewest

private theorem withPrefix_snoc (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  unfold withPrefix
  rw [withPrefixAux_snoc_inv]
  rfl

/-- An event that is no arrival keeps the newest octets. -/
theorem newestOctet_snoc_nonrx (a : Agreed) (p : List Event) (e : Event) (he : e.rx? = none)
    (y : UInt32) : newestOctet a (p ++ [e]) y = newestOctet a p y := by
  unfold newestOctet sackTrigger
  rw [withPrefix_snoc, List.filterMap_append]
  simp only [he, Option.map_none, List.filterMap_cons_none, List.filterMap_nil, List.append_nil]
  cases (List.filterMap (fun pe => Option.map (fun x => (pe.1, x)) pe.2.rx?) (withPrefix p)).getLast? with
  | none => rfl
  | some qr =>
    obtain ⟨q, r⟩ := qr
    dsimp only
    split_ifs <;> rfl

/-- An arrival that is not processed leaves no newest octets. -/
theorem newestOctet_snoc_unprocessed (a : Agreed) (p : List Event) (x : Rx)
    (hx : x.d.action ≠ .process) (y : UInt32) :
    newestOctet a (p ++ [.received x]) y = false := by
  have ht : x.taken = false := by
    unfold Rx.taken
    simp [hx]
  have hf : List.filterMap (fun pe : List Event × Event => Option.map (fun x => (pe.1, x)) pe.2.rx?)
      [(p, .received x)] = [(p, x)] := rfl
  unfold newestOctet sackTrigger
  rw [withPrefix_snoc, List.filterMap_append, hf, List.getLast?_concat]
  dsimp only
  simp only [ht, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> rfl

/-- The accepted positions of an arrival `x` after the log `p` in its data, before a FIN kept
before it. -/
def acceptedPositions (a : Agreed) (p : List Event) (x : Rx) : List UInt32 :=
  (receivePositions a p x).filter (fun y => inRange32 x.seg.firstDataSeq x.seg.data.length y &&
    match (receiveState a p).bind (·.fin) with
    | some f => lt32 y f
    | none => true)

/-- The octets `sackTrigger` names for an arrival `x` after the log `p`: its accepted
positions, and for an arrival that does not reach RCV.NXT only up to the first one it did not
retain. -/
def triggerPositions (a : Agreed) (p : List Event) (x : Rx) : List UInt32 :=
  (acceptedPositions a p x).takeWhile
    (fun y => inRange32 x.seg.firstDataSeq x.seg.data.length x.d.rcvNxt || x.d.queued.contains y)

/-- After an arrival, the newest octets are those of `triggerPositions` when the arrival was
taken and did not advance the Acknowledgment Number. -/
theorem newestOctet_snoc_received (a : Agreed) (p : List Event) (x : Rx) (y : UInt32) :
    newestOctet a (p ++ [.received x]) y =
      (x.taken && !inRange32 x.seg.firstDataSeq x.seg.data.length x.d.rcvNxt &&
        inRange32 ((triggerPositions a p x).headD x.seg.firstDataSeq)
          (triggerPositions a p x).length y) := by
  have hf : List.filterMap (fun pe : List Event × Event => Option.map (fun x => (pe.1, x)) pe.2.rx?)
      [(p, .received x)] = [(p, x)] := rfl
  unfold newestOctet sackTrigger
  rw [withPrefix_snoc, List.filterMap_append, hf, List.getLast?_concat]
  dsimp only
  cases ht : x.taken
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    split_ifs <;> rfl
  · simp only [↓reduceIte, Bool.true_and]
    rfl

/-- Events that are no arrivals keep the newest octets. -/
theorem newestOctet_append_nonrx (a : Agreed) (p X : List Event) (hX : ∀ e ∈ X, e.rx? = none)
    (y : UInt32) : newestOctet a (p ++ X) y = newestOctet a p y := by
  induction X using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton X e ih =>
    rw [← List.append_assoc, newestOctet_snoc_nonrx a _ e (hX e (by simp)),
      ih (fun e' h => hX e' (by simp [h]))]

section
variable {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- With no run held the newest-segment clause says nothing. -/
theorem earlyLastNewest_of_len_zero (h0 : row.early.len.val = 0) : EarlyLastNewest lwE row inc :=
  fun _ hlen => absurd h0 (Nat.pos_iff_ne_zero.mp hlen)

/-- With no newest octet at or past RCV.NXT the newest-segment clause says nothing. -/
theorem earlyLastNewest_of_none
    (h : ∀ y, newestOctet inc.agreed inc.proto y = true →
      le32 (UInt32.ofNat row.recv.next.val) y = true → False) :
    EarlyLastNewest lwE row inc :=
  fun _ _ y hy hle => (h y hy hle).elim

/-- The clause carries to a row with a four-tuple only where the old row had one, the same
RCV.NXT, runs and `early_last`, against a log whose newest octets are among the old ones. -/
theorem EarlyLastNewest.of_same {row' : conn.Conn Bf Rn} {inc' : Inc Msg}
    (h : EarlyLastNewest lwE row inc) (hft : HasFourTuple row'.state → HasFourTuple row.state)
    (hnext : row'.recv.next = row.recv.next) (hearly : row'.early = row.early)
    (hlast : row'.recv_cold.early_last = row.recv_cold.early_last)
    (hnew : ∀ y, newestOctet inc'.agreed inc'.proto y = true →
      newestOctet inc.agreed inc.proto y = true) :
    EarlyLastNewest lwE row' inc' := by
  intro h4 hlen y hy hle
  rw [hearly] at hlen
  rw [hnext] at hle
  rw [hearly, hlast]
  exact h (hft h4) hlen y (hnew y hy) hle

end

end TcpLayerTopSackNewest
