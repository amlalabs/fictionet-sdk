import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint
import TcpProtoSpec.SackRecovery

/-! # RFC 6675

SACK loss recovery (sections 4 and 5): every sentence with a BCP 14 MUST, SHALL, SHOULD, REQUIRED or
RECOMMENDED, in the sections listed. Rows as in `RfcRequirements/Command.lean`.
-/

#rfc_document "RFC 6675" "rfc6675.txt" "upper" "4" "5"

#rfc_requirement "RFC 6675" "§4 s4"
  "For the purposes of the algorithm defined in this document, the scoreboard SHOULD implement the following functions:" => not_applicable "RFC 6675 §4: describes the internal structure of a 6675 sender ('the scoreboard SHOULD implement the following functions'); RFC 5681 §4.3 leaves the algorithm open"

#rfc_requirement "RFC 6675" "§4 s7"
  "Note: SACK information is advisory and therefore SACKed data MUST NOT be removed from the TCP's retransmission buffer until the data is cumulatively acknowledged [RFC2018]." => stated TcpProtoSpec.TimeoutResendOk

#rfc_requirement "RFC 6675" "§4 s13"
  "This routine traverses the sequence space from HighACK to HighData and MUST set the \"pipe\" variable to an estimate of the number of octets that are currently in transit between the TCP sender and the TCP receiver." => stated TcpProtoSpec.SackRecovery.PipeOk

#rfc_requirement "RFC 6675" "§4 s24"
  "NextSeg () MUST return the sequence number range of the next segment that is to be transmitted, per the following rules:" => stated TcpProtoSpec.SackRecovery.NextSeg1Ok

#rfc_requirement "RFC 6675" "§4 s25"
  "(1) If there exists a smallest unSACKed sequence number 'S2' that meets the following three criteria for determining loss, the sequence range of one segment of up to SMSS octets starting with S2 MUST be returned." => stated TcpProtoSpec.SackRecovery.NextSeg1Ok TcpProtoSpec.SackRecovery.Rule1

#rfc_requirement "RFC 6675" "§4 s29"
  "(2) If no sequence number 'S2' per rule (1) exists but there exists available unsent data and the receiver's advertised window allows, the sequence range of one segment of up to SMSS octets of previously unsent data starting with sequence number HighData+1 MUST be returned." => missing

#rfc_requirement "RFC 6675" "§4 s30"
  "(3) If the conditions for rules (1) and (2) fail, but there exists an unSACKed sequence number 'S3' that meets the criteria for detecting loss given in steps (1.a) and (1.b) above (specifically excluding step (1.c)), then one segment of up to SMSS octets starting with S3 SHOULD be returned." => missing

#rfc_requirement "RFC 6675" "§4 s32"
  "If HighACK is greater than RescueRxt (or RescueRxt is undefined), then one segment of up to SMSS octets that MUST include the highest outstanding unSACKed sequence number SHOULD be returned, and RescueRxt set to RecoveryPoint." => missing

#rfc_requirement "RFC 6675" "§4 s33"
  "HighRxt MUST NOT be updated." => missing

#rfc_requirement "RFC 6675" "§4 s40"
  "(5) If the conditions for each of (1), (2), (3), and (4) are not met, then NextSeg () MUST indicate failure, and no segment is returned." => missing

#rfc_requirement "RFC 6675" "§5 s1"
  "Upon the receipt of any ACK containing SACK information, the scoreboard MUST be updated via the Update () routine." => not_applicable "RFC 6675 §5: an internal step of a 6675 sender ('the scoreboard MUST be updated via the Update () routine'); RFC 5681 §4.3 leaves the algorithm open"

#rfc_requirement "RFC 6675" "§5 s2"
  "If the incoming ACK is a cumulative acknowledgment, the TCP MUST reset DupAcks to zero." => stated TcpProtoSpec.LossDetectedOk TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 6675" "§5 s3"
  "If the incoming ACK is a duplicate acknowledgment per the definition in Section 2 (regardless of its status as a cumulative acknowledgment), and the TCP is not currently in loss recovery, the TCP MUST increase DupAcks by one and take the following steps:" => stated TcpProtoSpec.LossDetectedOk TcpProtoSpec.CongestionStepOk

#rfc_requirement "RFC 6675" "§5 s23"
  "Once a TCP is in the loss recovery phase, the following procedure MUST be used for each arriving ACK:" => stated TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 6675" "§5 s24"
  "(A) An incoming cumulative ACK for a sequence number greater than RecoveryPoint signals the end of loss recovery, and the loss recovery phase MUST be terminated." => stated TcpProtoSpec.repairs TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 6675" "§5 s25"
  "Any information contained in the scoreboard for sequence numbers greater than the new value of HighACK SHOULD NOT be cleared when leaving the loss recovery phase." => not_applicable "RFC 6675 §5: about the sender's scoreboard memory ('SHOULD NOT be cleared'), not observable on the wire"

#rfc_requirement "RFC 6675" "§5 s26"
  "(B) Upon receipt of an ACK that does not cover RecoveryPoint, the following actions MUST be taken:" => stated TcpProtoSpec.SackRecovery.PipeOk

#rfc_requirement "RFC 6675" "§5 s29"
  "(C) If cwnd - pipe >= 1 SMSS, the sender SHOULD transmit one or more segments as follows:" => stated TcpProtoSpec.SackRecovery.RoomOk

#rfc_requirement "RFC 6675" "§5 s30"
  "(C.1) The scoreboard MUST be queried via NextSeg () for the sequence number range of the next segment to transmit (if any), and the given segment sent." => stated TcpProtoSpec.SackRecovery.NextSeg1Ok

#rfc_requirement "RFC 6675" "§5 s32"
  "(C.2) If any of the data octets sent in (C.1) are below HighData, HighRxt MUST be set to the highest sequence number of the retransmitted segment unless NextSeg () rule (4) was invoked for this retransmission." => stated TcpProtoSpec.SackRecovery.RetransmittedOk

#rfc_requirement "RFC 6675" "§5.1 s2"
  "As a result, [RFC2018] suggests that a TCP sender SHOULD expunge the SACK information gathered from a receiver upon a retransmission timeout (RTO) \"since the timeout might indicate that the data receiver has reneged.\"" => stated TcpProtoSpec.sackIsLost

#rfc_requirement "RFC 6675" "§5.1 s3"
  "Additionally, a TCP sender MUST \"ignore prior SACK information in determining which data to retransmit.\"" => stated TcpProtoSpec.TimeoutResendOk

#rfc_requirement "RFC 6675" "§5.1 s7"
  "Further, a SACK TCP sender SHOULD utilize all SACK information made available during the loss recovery following an RTO." => not_applicable "RFC 6675 §5.1: the selection after an RTO 'is not specified in this document'; no checkable rule"

#rfc_requirement "RFC 6675" "§5.1 s8"
  "If an RTO occurs during loss recovery as specified in this document, RecoveryPoint MUST be set to HighData." => stated TcpProtoSpec.LossDetectedOk

#rfc_requirement "RFC 6675" "§5.1 s9"
  "Further, the new value of RecoveryPoint MUST be preserved and the loss recovery algorithm outlined in this document MUST be terminated." => stated TcpProtoSpec.LossDetectedOk TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 6675" "§5.1 s10"
  "In addition, a new recovery phase (as described in Section 5) MUST NOT be initiated until HighACK is greater than or equal to the new value of RecoveryPoint." => stated TcpProtoSpec.LossDetectedOk

#rfc_requirement "RFC 6675" "§5.1 s11"
  "As described in Sections 4 and 5, Update () SHOULD continue to be used appropriately upon receipt of ACKs." => not_applicable "RFC 6675 §5.1: an internal step ('Update () SHOULD continue'); the selection after an RTO 'is not specified in this document'"

#rfc_requirement "RFC 6675" "§5.1 s14"
  "In this case, a TCP sender SHOULD use this SACK information when determining what data should be sent in each segment following an RTO." => not_applicable "RFC 6675 §5.1: 'The exact algorithm for this selection is not specified in this document'; no checkable rule"

#rfc_requirements "RFC 6675"
