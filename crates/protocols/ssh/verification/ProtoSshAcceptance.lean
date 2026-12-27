import RfcAcceptance
import SshProofs.Top.Rfc
import SshProofs.Top.RfcCheck
import SshProofs.Top.RfcMessagesCheck
import SshProofs.Top.RfcWriteCheck
import SshProofs.Top.ModesCheck
import SshProofs.Top.AuthWriteCheck
import SshProofs.Top.Greeting
import SshProofs.Top.HostKeyCheck

/-! # RFC acceptance: the SSH codec

The top theorems of `crates/protocols/ssh` (`SshRfc`), each checked against the
SSH spec (`rfc/ssh`, `SshProtoSpec`), with the inputs that meet its
hypotheses and the broken function it rules out (`SshRfcCheck`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ssh

#rfc_acceptance SshRfc.seal_rfc
  (witness := SshRfcCheck.seal_witness)
  (mutant packet.seal := @SshRfcCheck.sealNever)
  (refutes := SshRfcCheck.seal_refuted)
  (pin := 7306004404681369811)

#rfc_acceptance SshRfc.open_rfc
  (witness := SshRfcCheck.open_witness)
  (mutant packet.open := @SshRfcCheck.openNever)
  (refutes := SshRfcCheck.open_refuted)
  (pin := 1091021692757603733)

#rfc_acceptance SshRfc.recv_client_ident_rfc
  (witness := SshRfcCheck.client_ident_witness)
  (mutant ident.recv_client_ident := SshRfcCheck.clientNever)
  (refutes := SshRfcCheck.client_ident_refuted)
  (pin := 5905719880681505984)

#rfc_acceptance SshRfc.recv_server_ident_rfc
  (witness := SshRfcCheck.server_ident_witness)
  (mutant ident.recv_server_ident := SshRfcCheck.serverNever)
  (refutes := SshRfcCheck.server_ident_refuted)
  (pin := 6439263685116876114)

#rfc_acceptance SshRfc.ident_line_rfc
  (witness := SshRfcCheck.ident_line_witness)
  (mutant ident.ident_line := SshRfcCheck.lineNever)
  (refutes := SshRfcCheck.ident_line_refuted)
  (pin := 11129869371191748668)

#rfc_acceptance SshRfcMessages.message_parse_rfc
  (witness := SshRfcMessagesCheck.message_witness)
  (mutant ssh.Message.parse := SshRfcMessagesCheck.parseNever)
  (refutes := fun claim => SshRfcMessagesCheck.never_refutes _ (fun _ h => h) claim)
  (pin := 1662228206628254863)

#rfc_acceptance SshRfcMessages.check_mpint_rfc
  (witness := SshRfcMessagesCheck.mpint_witness)
  (mutant ssh.check_mpint := SshRfcMessagesCheck.mpintAlways)
  (refutes := fun claim => SshRfcMessagesCheck.mpint_refuted _ (fun _ h => h.1) claim)
  (pin := 13081118408421063511)

#rfc_acceptance SshRfcWrite.message_write_rfc
  (witness := SshRfcWriteCheck.write_witness)
  (mutant ssh.Message.write := SshRfcWriteCheck.writeNever)
  (refutes := fun claim => SshRfcWriteCheck.never_refuted _ (fun _ _ h => h) claim)
  (pin := 6909935456263971246)

#rfc_acceptance SshModes.check_modes_rfc
  (witness := SshModesCheck.modes_witness)
  (mutant ssh_connection.check_modes := SshModesCheck.modesAlways)
  (refutes := fun claim => SshModesCheck.modes_refuted _
    (fun _ h => match (h.1 _ rfl).1 with | ⟨l, e, hd, _⟩ => ⟨(l, e), hd⟩) claim)
  (pin := 2262072525553961555)

#rfc_acceptance SshAuthWrite.auth_write_rfc
  (witness := SshAuthWriteCheck.auth_witness)
  (mutant ssh.authentication.Message.write := SshAuthWriteCheck.authNever)
  (refutes := fun claim => SshAuthWriteCheck.never_refuted _ (fun _ _ h => h) claim)
  (pin := 4207092153034390154)

#rfc_acceptance SshGreeting.greeting_rfc
  (witness := SshGreeting.greeting_witness)
  (mutant ident.ident_line := SshGreeting.lineEmpty)
  (refutes := fun claim => SshGreeting.empty_refuted _
    (fun _ _ _ _ h => ⟨_, h.1 _ rfl .client⟩) claim)
  (pin := 5761203193010162291)

#rfc_acceptance SshHostKey.rsa_key_parse_rfc
  (witness := SshHostKeyCheck.parse_witness)
  (mutant ssh_host.RsaKey.parse := SshHostKeyCheck.keyNever)
  (refutes := fun claim => SshHostKeyCheck.key_parse_refuted _ (fun _ h => h) claim)
  (pin := 15169812128086101060)

#rfc_acceptance SshHostKey.rsa_key_write_rfc
  (witness := SshHostKeyCheck.write_key_witness)
  (mutant ssh_host.RsaKey.write := SshHostKeyCheck.keyWriteNever)
  (refutes := fun claim => SshHostKeyCheck.key_write_refuted _ (fun _ _ _ h => h) claim)
  (pin := 3949531430747320211)

#rfc_acceptance SshHostKey.rsa_signature_parse_rfc
  (witness := SshHostKeyCheck.parse_witness)
  (mutant ssh_host.RsaSignature.parse := SshHostKeyCheck.sigNever)
  (refutes := fun claim => SshHostKeyCheck.sig_parse_refuted _ (fun _ h => h) claim)
  (pin := 14411080459194012116)

#rfc_acceptance SshHostKey.rsa_signature_write_rfc
  (witness := SshHostKeyCheck.write_sig_witness)
  (mutant ssh_host.RsaSignature.write := SshHostKeyCheck.sigWriteNever)
  (refutes := fun claim => SshHostKeyCheck.sig_write_refuted _ (fun _ _ _ h => h) claim)
  (pin := 9210052332009356086)

#rfc_coverage (spec := SshProtoSpec)
  Ssh.SendPacket => SshRfc.seal_rfc
  Ssh.RecvPacketForm => SshRfc.open_rfc
  Ssh.recvClientIdent => SshRfc.recv_client_ident_rfc
  Ssh.recvServerIdent => SshRfc.recv_server_ident_rfc
  Ssh.identLine => SshRfc.ident_line_rfc
  Ssh.Ident.SendValid => SshRfc.ident_line_rfc
  Ssh.decodeMsg => SshRfcMessages.message_parse_rfc
  Ssh.encodeMsg => SshRfcWrite.message_write_rfc
  Ssh.RecvAllowed => SshRfcMessages.message_parse_rfc
  Ssh.Msg.SendValid => SshRfcWrite.message_write_rfc
  Ssh.decodeHostKey => SshHostKey.rsa_key_parse_rfc
  Ssh.decodeSignature => SshHostKey.rsa_signature_parse_rfc
  Ssh.encSignature => SshHostKey.rsa_signature_write_rfc
  Ssh.decodeModes => SshModes.check_modes_rfc
  Ssh.encModes => SshModes.check_modes_rfc
  Ssh.AuthSigSendOk => not covered
  Ssh.AuthSigVerifies => not covered
  Ssh.ClientAcceptsEcdhReply => not covered
  Ssh.ClientAcceptsGexReply => not covered
  Ssh.ClientAcceptsReply => not covered
  Ssh.ClientDhOk => not covered
  Ssh.ClientEcdhOk => not covered
  Ssh.ClientGexOk => not covered
  Ssh.ClientGreetingSendValid => SshGreeting.greeting_rfc
  Ssh.FitsU32 => SshRfcWrite.message_write_rfc
  Ssh.GreetingSendValid => SshGreeting.greeting_rfc
  Ssh.MaySend => SshRfcWrite.message_write_rfc
  Ssh.MaySendIn => SshRfcWrite.message_write_rfc
  Ssh.ModesSendValid => SshModes.check_modes_rfc
  Ssh.MpintRep => SshRfcMessages.check_mpint_rfc
  Ssh.NatPrime => not covered
  Ssh.PeerIdentOk => not covered
  Ssh.PublicKeyBlobOk => SshHostKey.rsa_key_write_rfc
  Ssh.RecvLimits => not covered
  Ssh.RsaVerifies => not covered
  Ssh.SafePrime => not covered
  Ssh.ServerDhOk => not covered
  Ssh.ServerEcdhReplyOk => not covered
  Ssh.ServerGexGroupOk => not covered
  Ssh.ServerGexReplyOk => not covered
  Ssh.ServerGreetingSendValid => SshGreeting.greeting_rfc
  Ssh.ServerKexdhReplyOk => not covered
  Ssh.SignatureSendOk => not covered
  Ssh.SignatureSendValid => not covered
  Ssh.SignatureVerifies => not covered
  Ssh.ecdhPrivateOk => not covered
  Ssh.signatureFormatMatches => SshHostKey.rsa_signature_parse_rfc
  Ssh.AuthMethod.SendValid => not covered
  Ssh.ChanReq.SendValid => not covered
  Ssh.ChanType.SendValid => not covered
  Ssh.GlobalReq.SendValid => not covered
  Ssh.KexInit.SendValid => SshRfcWrite.message_write_rfc
  Ssh.Prims.zlibOk => not covered
