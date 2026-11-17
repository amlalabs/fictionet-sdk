import SshSatisfiable.Protocol

namespace SshSpec.Satisfiable.Session

open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

noncomputable def sendPayloads : List Bytes := (sentMsgs events).map encodeMsg
noncomputable def receivePayloads : List Bytes := connection.recvPayloads

noncomputable def sendWire : Bytes := encode (epochAt prims .s2c [kexOutput]) sendPayloads
noncomputable def receiveWire : Bytes := encode (epochAt prims .c2s [kexOutput]) receivePayloads

theorem send_payload_bounds (b : Bytes) (member : b ∈ sendPayloads) :
    0 < b.length ∧ b.length ≤ 1024 := by
  have all : sendPayloads.all (fun b => decide (0 < b.length ∧ b.length ≤ 1024)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all b member)

theorem receive_payload_bounds (b : Bytes) (member : b ∈ receivePayloads) :
    0 < b.length ∧ b.length ≤ 1024 := by
  have all : receivePayloads.all (fun b => decide (0 < b.length ∧ b.length ≤ 1024)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all b member)

theorem send_newkeys_count : (sendPayloads.filter (· == [21])).length = 1 := by decide +kernel
theorem receive_newkeys_count : (receivePayloads.filter (· == [21])).length = 1 := by decide +kernel

theorem epoch_bound (pay : List Bytes) (i : Nat)
    (count : (pay.filter (· == [21])).length = 1) : epochIdx pay i ≤ 1 := by
  have bound := (List.Sublist.filter (fun b => b == [21]) (List.take_sublist i pay)).length_le
  rw [count] at bound
  exact bound

theorem epoch_exists (d : Dir) (e : Nat) (within : e ≤ 1) :
    ∃ s, epochAt toyPrims d [kexOutput] e = some s := by
  have cases : e = 0 ∨ e = 1 := by omega
  rcases cases with rfl | rfl
  · exact ⟨EpochState.initial, rfl⟩
  · refine ⟨(epochFromKex toyPrims exchangeDigest d kexOutput).getD EpochState.initial, ?_⟩
    cases d <;> rfl

theorem short_packets (d : Dir) (pay : List Bytes)
    (bounds : ∀ b ∈ pay, 0 < b.length ∧ b.length ≤ 1024)
    (count : (pay.filter (· == [21])).length = 1) :
    SendDirectionOk prims d [kexOutput] ownLimits pay (encode (epochAt prims d [kexOutput]) pay) := by
  apply encode_ok
  intro i hi
  have member : pay.getD i [] ∈ pay := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨positive, small⟩ := bounds _ member
  obtain ⟨s, hs⟩ := epoch_exists d (epochIdx pay i) (epoch_bound pay i count)
  have unenc := unencOf_small s (pay.getD i [])
  have mac := macLen_small s
  refine ⟨s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [epochIdxExcept_nil_eq]
    exact hs
  · intro empty
    rw [empty] at positive
    exact Nat.lt_irrefl 0 positive
  · change (pay.getD i []).length ≤ 32768
    omega
  · change (unencOf s (pay.getD i [])).length + s.mac.len ≤ 35000
    omega
  · omega

theorem send_direction : SendDirectionOk prims .s2c [kexOutput] ownLimits sendPayloads sendWire :=
  short_packets .s2c sendPayloads send_payload_bounds send_newkeys_count

theorem receive_direction : SendDirectionOk prims .c2s [kexOutput] ownLimits receivePayloads receiveWire :=
  short_packets .c2s receivePayloads receive_payload_bounds receive_newkeys_count

theorem receive_sound : RecvDirectionSound prims .c2s [kexOutput] ownLimits
    receiveWire receivePayloads [] := by
  refine ⟨receiveWire, [], by simp, ?_⟩
  change DirectionWire RecvPacketForm toyPrims .c2s [kexOutput] ownLimits
    receivePayloads receiveWire [] true
  have direction : SendDirectionOk toyPrims .c2s [kexOutput] ownLimits receivePayloads receiveWire :=
    receive_direction
  exact Runs.dw_allowEmpty (directionWire_send_recv direction)

theorem receive_wire_nonempty : receiveWire ≠ [] := by decide +kernel

theorem discarded_none : connection.discardedPackets = [] := by decide +kernel

theorem epoch_compression_none (d : Dir) (e : Nat) (s : EpochState)
    (epoch : epochAt prims d [kexOutput] e = some s) : s.comp = .none := by
  rcases e with _ | _ | e
  · cases epoch
    rfl
  · have actual : epochAt prims d [kexOutput] 1 =
        some ((epochFromKex prims exchangeDigest d kexOutput).getD EpochState.initial) := by
      cases d <;> rfl
    rw [actual] at epoch
    cases epoch
    cases d <;> rfl
  · simp [epochAt] at epoch

theorem framing_prims (s : EpochState) : s.framing prims = s.framing toyPrims := by
  unfold EpochState.framing
  congr 1

/-- The advertised maximum carries both ordinary and extended data for
every payload and every valid compression history under these epochs. -/
theorem max_channel_packet (s : EpochState) (compression : s.comp = .none) :
    MaxPacketAdvertOk prims ownLimits s 32755 := by
  refine ⟨by decide, ?_⟩
  intro inputs outputs _ recipient code data within m member
  have size : (encodeMsg m).length ≤ data.length + 13 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    all_goals simp only [encodeMsg, encU32, encStr, List.length_cons,
      List.length_append, length_beNat, List.length_nil]
    all_goals omega
  have payload : (encodeMsg m).length ≤ 32768 := by omega
  have unenc := unencOf_small s (encodeMsg m)
  have mac := macLen_small s
  refine ⟨encodeMsg m, unencOf s (encodeMsg m),
    (s.framing prims).mac (seqNo inputs.length) (unencOf s (encodeMsg m)), ?_, ?_⟩
  · rw [compression]
    rfl
  · have framed := sendPacket_unencOf s 35000 (seqNo inputs.length) (encodeMsg m)
      (by omega) (by omega)
    rw [framing_prims]
    change SendPacket (s.framing toyPrims) 35000 (seqNo inputs.length) (encodeMsg m)
      (unencOf s (encodeMsg m)) ((s.framing toyPrims).mac (seqNo inputs.length) (unencOf s (encodeMsg m)))
    simpa only [compOf, compression] using framed

#print axioms send_direction
#print axioms receive_direction
#print axioms receive_sound
#print axioms receive_wire_nonempty
#print axioms discarded_none
#print axioms max_channel_packet

end SshSpec.Satisfiable.Session
