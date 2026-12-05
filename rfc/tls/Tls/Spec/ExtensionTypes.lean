
section
namespace Tls

/-! §4.2 `ExtensionType`. -/
namespace ExtType
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def serverName : UInt16 := 0
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def maxFragmentLength : UInt16 := 1
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def statusRequest : UInt16 := 5
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def supportedGroups : UInt16 := 10
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def signatureAlgorithms : UInt16 := 13
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def useSrtp : UInt16 := 14
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def heartbeat : UInt16 := 15
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def alpn : UInt16 := 16
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def signedCertificateTimestamp : UInt16 := 18
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def clientCertificateType : UInt16 := 19
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def serverCertificateType : UInt16 := 20
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def padding : UInt16 := 21
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def preSharedKey : UInt16 := 41
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def earlyData : UInt16 := 42
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def supportedVersions : UInt16 := 43
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def cookie : UInt16 := 44
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def pskKeyExchangeModes : UInt16 := 45
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def certificateAuthorities : UInt16 := 47
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def oidFilters : UInt16 := 48
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def postHandshakeAuth : UInt16 := 49
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def signatureAlgorithmsCert : UInt16 := 50
/- RFC text (verbatim):
RFC 8446 4.2:
  enum {
      server_name(0),                             /* RFC 6066 */
      max_fragment_length(1),                     /* RFC 6066 */
      status_request(5),                          /* RFC 6066 */
      supported_groups(10),                       /* RFC 8422, 7919 */
      signature_algorithms(13),                   /* RFC 8446 */
      use_srtp(14),                               /* RFC 5764 */
      heartbeat(15),                              /* RFC 6520 */
      application_layer_protocol_negotiation(16), /* RFC 7301 */
      signed_certificate_timestamp(18),           /* RFC 6962 */
      client_certificate_type(19),                /* RFC 7250 */
      server_certificate_type(20),                /* RFC 7250 */
      padding(21),                                /* RFC 7685 */
      pre_shared_key(41),                         /* RFC 8446 */
      early_data(42),                             /* RFC 8446 */
      supported_versions(43),                     /* RFC 8446 */
      cookie(44),                                 /* RFC 8446 */
      psk_key_exchange_modes(45),                 /* RFC 8446 */
      certificate_authorities(47),                /* RFC 8446 */
      oid_filters(48),                            /* RFC 8446 */
      post_handshake_auth(49),                    /* RFC 8446 */
      signature_algorithms_cert(50),              /* RFC 8446 */
      key_share(51),                              /* RFC 8446 */
      (65535)
  } ExtensionType;
-/
def keyShare : UInt16 := 51
/- RFC text (verbatim):
RFC 6961 2.1:
  The extension defined by this document is indicated by
  "status_request_v2" in the ExtensionType enum (originally defined by
  [RFC6066]), which uses the following value:

    enum {
      status_request_v2(17), (65535)
    } ExtensionType;

RFC 8446 4.4.2.1:
  Note: The status_request_v2 extension [RFC6961] is deprecated.
  TLS 1.3 servers MUST NOT act upon its presence or information in it
  when processing ClientHello messages; in particular, they MUST NOT
  send the status_request_v2 extension in the EncryptedExtensions,
  CertificateRequest, or Certificate messages.  TLS 1.3 servers MUST be
  able to process ClientHello messages that include it, as it MAY be
  sent by clients that wish to use it in earlier protocol versions.
-/
/-- RFC 6961 `status_request_v2`, named in §4.4.2.1. -/
def statusRequestV2 : UInt16 := 17
/- RFC text (verbatim):
RFC 9001 8.2:
  QUIC transport parameters are carried in a TLS extension.  Different
  versions of QUIC might define a different method for negotiating
  transport configuration.

  Including transport parameters in the TLS handshake provides
  integrity protection for these values.

     enum {
        quic_transport_parameters(0x39), (65535)
     } ExtensionType;
-/
/-- RFC 9001 §8.2 `quic_transport_parameters`. -/
def quicTransportParameters : UInt16 := 57
end ExtType

end Tls
end
