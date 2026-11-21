import Http1Properties.Liveness
import Http1Properties.DoNothing
import Http1Properties.OneMeaning
import Http1Properties.LengthBodyStep
import Http1Properties.Endless
import Http1Properties.ResponseMeaning
import Http1Properties.RoundTrip
import Http1Properties.ClientWitness
import Http1Properties.TlsWitness

/-!
# What the properties rest on

Each line prints the axioms under one theorem. Only `propext`, `Classical.choice`
and `Quot.sound` may appear.
-/

open Http1Spec.Properties

#print axioms peer_close_allowed
#print axioms serverRun_stopOk
#print axioms clientRun_stopOk
#print axioms tlsClientRun_ok
#print axioms tlsServerRun_ok
#print axioms tlsClientRun_tls
#print axioms tlsServerRun_tls
#print axioms tlsClientNoAlert_refused
#print axioms lengthWhole_stopOk
#print axioms lengthShort_stopOk
#print axioms silentOnContinue_traceOk
#print axioms silentOnContinue_refused
#print axioms silentAfterClose_traceOk
#print axioms silentAfterClose_refused
#print axioms silentAfterContinue_traceOk
#print axioms silentAfterContinue_refused
#print axioms clientSilentAfterClose_traceOk
#print axioms clientSilentAfterClose_refused
#print axioms clientSilentOnClose_traceOk
#print axioms clientSilentOnClose_refused
#print axioms lengthSilent_traceOk
#print axioms lengthSilent_refused
#print axioms server_close_step
#print axioms client_close_step
#print axioms server_continue_step
#print axioms server_answers_continue
#print axioms server_answers_continue_premise
#print axioms server_closes_after_response
#print axioms server_closes_after_response_premise
#print axioms server_final_after_continue
#print axioms server_final_after_continue_premise
#print axioms client_closes_after_response
#print axioms client_closes_after_own_close
#print axioms client_closes_premise
#print axioms lengthBody_incomplete_then_close
#print axioms lengthBody_premise
#print axioms server_never_stuck
#print axioms get_accepted
#print axioms get_not_wait
#print axioms waitingServer_refused
#print axioms noHost_not_close
#print axioms deliveringServer_conforms
#print axioms deliveringServer_delivers
#print axioms recvRequest_unique
#print axioms recvRequest_unique_premise
#print axioms after_binding
#print axioms lengthBody_never_stuck
#print axioms range_map_split
#print axioms endless_never_closes
#print axioms endlessRun_traceOk
#print axioms endlessRun_finalAfterContinue
#print axioms endlessRun_answers_all
#print axioms recvResponse_unique
#print axioms recvResponse_unique_premise
#print axioms recvResponse_agree
#print axioms recvResponse_fold_two_readings
#print axioms recipientList_iff_parts
#print axioms recvFieldSection_trimmed
#print axioms recvFieldSectionL_trimmed
#print axioms transferInfo_exists
#print axioms fieldLine_recv
#print axioms sendFields_recv
#print axioms chunkedSend_recv
#print axioms head_split
#print axioms request_roundTrip
#print axioms request_roundTrip_only
#print axioms request_roundTrip_premise
#print axioms response_roundTrip
#print axioms response_roundTrip_premise
#print axioms hello_sendOk
#print axioms notFound_sendOk
#print axioms client_never_stuck
#print axioms deliveringClient_conforms
#print axioms deliveringClient_delivers
#print axioms noContent_recv
#print axioms noContent_within
#print axioms abortingClient_refused
#print axioms noContent_abort_beyond
