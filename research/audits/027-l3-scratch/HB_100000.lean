import N13Cert.FrameData
open N101213Core N13Cert
set_option maxHeartbeats 100000 in
theorem hb_F4 : Z13_4.check = true := by decide +kernel
