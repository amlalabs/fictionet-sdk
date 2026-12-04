import RfcRequirements.Command
import TcpProtoSpec
import TcpProtoSpec.Endpoint

/-! # RFC 2018

TCP Selective Acknowledgment options: every sentence with a BCP 14 MUST,
SHALL, SHOULD, REQUIRED or RECOMMENDED.

Each row: the requirement's ID and its text, as `#rfc_document` finds them
in `rfc/texts/rfc2018.txt`, then the rfc/ rules that state it, `missing`, or
`not_applicable` with the RFC's reason (see `RfcRequirements/Command.lean`).
-/

#rfc_document "RFC 2018" "rfc2018.txt" "upper"

#rfc_requirement "RFC 2018" "§2 s2"
  "It MUST NOT be sent on non-SYN segments." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 2018" "§4 s2"
  "If the data receiver generates SACK options under any circumstance, it SHOULD generate them under all permitted circumstances." => stated TcpProtoSpec.SackFullOk

#rfc_requirement "RFC 2018" "§4 s3"
  "If the data receiver has not received a SACK-Permitted option for a given connection, it MUST NOT send SACK options on that connection." => stated TcpProtoSpec.SendRules

#rfc_requirement "RFC 2018" "§4 s4"
  "If sent at all, SACK options SHOULD be included in all ACKs which do not ACK the highest sequence number in the data receiver's queue." => stated TcpProtoSpec.SackFullOk

#rfc_requirement "RFC 2018" "§4 s7"
  "The receiver SHOULD send an ACK for every valid segment that arrives containing new data, and each of these \"duplicate\" ACKs SHOULD bear a SACK option." => stated TcpProtoSpec.AckPromptOk TcpProtoSpec.ackNow TcpProtoSpec.SackFullOk

#rfc_requirement "RFC 2018" "§4 s9"
  "* The first SACK block (i.e., the one immediately following the kind and length fields in the option) MUST specify the contiguous block of data containing the segment which triggered this ACK, unless that segment advanced the Acknowledgment Number field in the header." => stated TcpProtoSpec.SackOptionOk

#rfc_requirement "RFC 2018" "§4 s11"
  "* The data receiver SHOULD include as many distinct SACK blocks as possible in the SACK option." => stated TcpProtoSpec.SackFullOk

#rfc_requirement "RFC 2018" "§4 s13"
  "* The SACK option SHOULD be filled out by repeating the most recently reported SACK blocks (based on first SACK blocks in previous SACK options) that are not subsets of a SACK block already included in the SACK option being constructed." => stated TcpProtoSpec.SackFullOk

-- partial: the sender's use of SACK information is RFC 6675 loss recovery (TcpProtoSpec.SackRecovery, the congestion sweep's); no rule says the sender records SACK blocks
#rfc_requirement "RFC 2018" "§5 s1"
  "Sender Behavior When receiving an ACK containing a SACK option, the data sender SHOULD record the selective acknowledgment for future reference." => missing

#rfc_requirement "RFC 2018" "§5 s11"
  "After a retransmit timeout the data sender SHOULD turn off all of the SACKed bits, since the timeout might indicate that the data receiver has reneged." => stated TcpProtoSpec.TimeoutResendOk

#rfc_requirement "RFC 2018" "§5 s12"
  "The data sender MUST retransmit the segment at the left edge of the window after a retransmit timeout, whether or not the SACKed bit is on for that segment." => stated TcpProtoSpec.RetransmittedOnExpiry TcpProtoSpec.RetransmittedInRun TcpProtoSpec.TimeoutResendOk

#rfc_requirement "RFC 2018" "§5.1 s2"
  "However, the congestion control algorithms present in the de facto standard TCP implementations MUST be preserved [Stevens94]." => stated TcpProtoSpec.CongestionRecordsOk TcpProtoSpec.CwndBoundOk TcpProtoSpec.LossRecoveryOk

#rfc_requirement "RFC 2018" "§5.1 s8"
  "Because the data receiver is allowed to discard SACKed data, when a retransmit timeout occurs the data sender MUST ignore prior SACK information in determining which data to retransmit." => stated TcpProtoSpec.TimeoutResendOk

#rfc_requirement "RFC 2018" "§8 s5"
  "* The first SACK block MUST reflect the newest segment." => stated TcpProtoSpec.SackOptionOk

#rfc_requirement "RFC 2018" "§8 s6"
  "Even if the newest segment is going to be discarded and the receiver has already discarded adjacent segments, the first SACK block MUST report, at a minimum, the left and right edges of the newest segment." => stated TcpProtoSpec.SackOptionOk

#rfc_requirement "RFC 2018" "§8 s7"
  "* Except for the newest segment, all SACK blocks MUST NOT report any old data which is no longer actually held by the receiver." => stated TcpProtoSpec.SackBlockOk TcpProtoSpec.SackOptionOk

#rfc_requirement "RFC 2018" "§8 s8"
  "Since the data receiver may later discard data reported in a SACK option, the sender MUST NOT discard data before it is acknowledged by the Acknowledgment Number field in the TCP header." => stated TcpProtoSpec.SendSequenceOk TcpProtoSpec.RetransmittedOnExpiry TcpProtoSpec.TimeoutResendOk

#rfc_requirements "RFC 2018"
