module

public import Dyadic.RankOne.RamProgram2
public import Dyadic.RankOne.RamTrace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace Dyadic.RankOne

/-! ## Final solver program

`ramBodyEF` holds the candidate-evaluation, triangular-verification and
emission code at fresh labels `760 ≤ pc < 1261`; `solverInstrAt` extends
`linkedInstrAt2` with a jump at 496 into the checker entry and a real
`haltZ` reject halt at 498. All other labels delegate to the linked
program, so the content and parameter traces are preserved on strict prefixes. -/

def pcCheckerEntry : ℕ := 760
def pcEvalEntry : ℕ := 918
def pcCenterEntry : ℕ := 1207
def pcSuccessHalt : ℕ := 907
def progLenSolver : ℕ := 1261

def ramBodyEF (pc : ℕ) : Instr :=
  if pc < 992 then
    if pc < 864 then
      if pc < 800 then
        if pc < 768 then
          match pc with
            | 760 => .movC rW rM
            | 761 => .movC rM rRowEnd
            | 762 => .constC rTmp2 2
            | 763 => .cmpEQC rCond rDiff rTmp2
            | 764 => .jumpIfC rCond 773
            | 765 => .constC rLo 0
            | 766 => .constD dZero 1
            | 767 => .movC rW rI
            | _ => .faultI
        else
          match pc with
            | 768 => .cmpLTC rCond rDiff rOne
            | 769 => .jumpIfC rCond 771
            | 770 => .jump 791
            | 771 => .movD dAcc dSh1
            | 772 => .jump 791
            | 773 => .addC rTmp2 rLo rLo
            | 774 => .addC rTmp2 rTmp2 rOne
            | 775 => .cmpEQC rCond rTmp2 rW
            | 776 => .jumpIfC rCond 784
            | 777 => .movC rW rI
            | 778 => .movC rM rRowEnd
            | 779 => .movC rDiff rTmp2
            | 780 => .addC rDiff rDiff rOne
            | 781 => .constC rLo 0
            | 782 => .constD dZero 1
            | 783 => .jump 791
            | 784 => .movC rW rI
            | 785 => .movC rM rRowEnd
            | 786 => .addC rDiff rTmp2 rOne
            | 787 => .addC rDiff rDiff rOne
            | 788 => .constD dZero 1
            | 789 => .constC rLo 0
            | 790 => .jump 791
            | 791 => .cmpLTC rCond rLo rN
            | 792 => .jumpIfC rCond 794
            | 793 => .jump 901
            | 794 => .movC rCursor rLo
            | 795 => .cmpLTC rCond rCursor rN
            | 796 => .jumpIfC rCond 799
            | 797 => .addC rLo rLo rOne
            | 798 => .jump 791
            | 799 => .cmpEQC rCond rCursor rLo
            | _ => .faultI
      else
        if pc < 832 then
          match pc with
            | 800 => .jumpIfC rCond 870
            | 801 => .jump 918
            | 802 => .movC rRowEnd rLo
            | 803 => .cmpLTC rCond rI rRowEnd
            | 804 => .jumpIfC rCond 808
            | 805 => .movC rHi rRowEnd
            | 806 => .movC rAddr rI
            | 807 => .jump 810
            | 808 => .movC rHi rI
            | 809 => .movC rAddr rRowEnd
            | 810 => .subC rTmp2 rAddr rHi
            | 811 => .addC rMid rN rN
            | 812 => .addC rMid rMid rOne
            | 813 => .subC rTmp rMid rHi
            | 814 => .mulC rMid rHi rTmp
            | 815 => .shrC rMid rMid rOne
            | 816 => .addC rAddr rMid rTmp2
            | 817 => .loadD dCell rAddr
            | 818 => .shrD dCell dCell rE
            | 819 => .jump 820
            | 820 => .addD dCell dCell dCell
            | 821 => .shlD dCell dCell rE
            | 822 => .shrD dCell dCell rE
            | 823 => .movD dTmp dCell
            | 824 => .movC rI rLo
            | 825 => .movC rRowEnd rLo
            | 826 => .cmpLTC rCond rI rRowEnd
            | 827 => .jumpIfC rCond 831
            | 828 => .movC rHi rRowEnd
            | 829 => .movC rAddr rI
            | 830 => .jump 833
            | 831 => .movC rHi rI
            | _ => .faultI
        else
          match pc with
            | 832 => .movC rAddr rRowEnd
            | 833 => .subC rTmp2 rAddr rHi
            | 834 => .addC rMid rN rN
            | 835 => .addC rMid rMid rOne
            | 836 => .subC rTmp rMid rHi
            | 837 => .mulC rMid rHi rTmp
            | 838 => .shrC rMid rMid rOne
            | 839 => .addC rAddr rMid rTmp2
            | 840 => .loadD dCell rAddr
            | 841 => .shrD dCell dCell rE
            | 842 => .jump 843
            | 843 => .mulD dCell dCell dSh1
            | 844 => .subD dTmp dTmp dCell
            | 845 => .constD dX 2
            | 846 => .jump 918
            | 847 => .mulD dX dTmp dX
            | 848 => .mulD dOut dSh1 dCell
            | 849 => .addD dX dX dOut
            | 850 => .movD dX dX
            | 851 => .movC rI rLo
            | 852 => .movC rRowEnd rCursor
            | 853 => .cmpLTC rCond rI rRowEnd
            | 854 => .jumpIfC rCond 858
            | 855 => .movC rHi rRowEnd
            | 856 => .movC rAddr rI
            | 857 => .jump 860
            | 858 => .movC rHi rI
            | 859 => .movC rAddr rRowEnd
            | 860 => .subC rTmp2 rAddr rHi
            | 861 => .addC rMid rN rN
            | 862 => .addC rMid rMid rOne
            | 863 => .subC rTmp rMid rHi
            | _ => .faultI
    else
      if pc < 928 then
        if pc < 896 then
          match pc with
            | 864 => .mulC rMid rHi rTmp
            | 865 => .shrC rMid rMid rOne
            | 866 => .addC rAddr rMid rTmp2
            | 867 => .loadD dCell rAddr
            | 868 => .shrD dCell dCell rE
            | 869 => .jump 894
            | 870 => .constD dTmp 1
            | 871 => .jump 918
            | 872 => .movD dSh1 dX
            | 873 => .movD dTmp dCell
            | 874 => .mulD dX dSh1 dTmp
            | 875 => .movC rI rLo
            | 876 => .movC rRowEnd rCursor
            | 877 => .cmpLTC rCond rI rRowEnd
            | 878 => .jumpIfC rCond 882
            | 879 => .movC rHi rRowEnd
            | 880 => .movC rAddr rI
            | 881 => .jump 884
            | 882 => .movC rHi rI
            | 883 => .movC rAddr rRowEnd
            | 884 => .subC rTmp2 rAddr rHi
            | 885 => .addC rMid rN rN
            | 886 => .addC rMid rMid rOne
            | 887 => .subC rTmp rMid rHi
            | 888 => .mulC rMid rHi rTmp
            | 889 => .shrC rMid rMid rOne
            | 890 => .addC rAddr rMid rTmp2
            | 891 => .loadD dCell rAddr
            | 892 => .shrD dCell dCell rE
            | 893 => .jump 894
            | 894 => .shlD dX dX rE
            | 895 => .shrD dX dX rE
            | _ => .faultI
        else
          match pc with
            | 896 => .eqD rCond dX dCell
            | 897 => .jumpIfC rCond 899
            | 898 => .constD dZero 0
            | 899 => .addC rCursor rCursor rOne
            | 900 => .jump 795
            | 901 => .constD dTmp 0
            | 902 => .eqD rCond dZero dTmp
            | 903 => .jumpIfC rCond 498
            | 904 => .constC rLo 0
            | 905 => .cmpLTC rCond rLo rN
            | 906 => .jumpIfC rCond 908
            | 907 => .haltZ
            | 908 => .constD dTmp 0
            | 909 => .movC rCursor rLo
            | 910 => .jump 918
            | 911 => .shlD dX dX rE
            | 912 => .addC rAddr rLo rLo
            | 913 => .storeD rAddr dX
            | 914 => .addC rAddr rAddr rOne
            | 915 => .storeD rAddr dCell
            | 916 => .addC rLo rLo rOne
            | 917 => .jump 905
            | 918 => .constC rTmp2 2
            | 919 => .cmpLTC rCond rDiff rTmp2
            | 920 => .jumpIfC rCond 926
            | 921 => .shrC rMid rDiff rOne
            | 922 => .addC rMid rMid rMid
            | 923 => .cmpEQC rCond rDiff rMid
            | 924 => .jumpIfC rCond 1108
            | 925 => .jump 1039
            | 926 => .cmpLTC rCond rDiff rOne
            | 927 => .jumpIfC rCond 934
            | _ => .faultI
      else
        if pc < 960 then
          match pc with
            | 928 => .movC rI rW
            | 929 => .movC rRowEnd rCursor
            | 930 => .constC rDiff 1
            | 931 => .jump 1207
            | 932 => .mulD dX dCell dAcc
            | 933 => .jump 1198
            | 934 => .movC rI rW
            | 935 => .movC rRowEnd rCursor
            | 936 => .cmpLTC rCond rI rRowEnd
            | 937 => .jumpIfC rCond 941
            | 938 => .movC rHi rRowEnd
            | 939 => .movC rAddr rI
            | 940 => .jump 943
            | 941 => .movC rHi rI
            | 942 => .movC rAddr rRowEnd
            | 943 => .subC rTmp2 rAddr rHi
            | 944 => .addC rMid rN rN
            | 945 => .addC rMid rMid rOne
            | 946 => .subC rTmp rMid rHi
            | 947 => .mulC rMid rHi rTmp
            | 948 => .shrC rMid rMid rOne
            | 949 => .addC rAddr rMid rTmp2
            | 950 => .loadD dCell rAddr
            | 951 => .shrD dCell dCell rE
            | 952 => .jump 953
            | 953 => .cmpEQC rCond rI rRowEnd
            | 954 => .jumpIfC rCond 956
            | 955 => .jump 959
            | 956 => .addD dCell dCell dCell
            | 957 => .shlD dCell dCell rE
            | 958 => .shrD dCell dCell rE
            | 959 => .movD dX dCell
            | _ => .faultI
        else
          match pc with
            | 960 => .movC rI rM
            | 961 => .movC rRowEnd rCursor
            | 962 => .cmpLTC rCond rI rRowEnd
            | 963 => .jumpIfC rCond 967
            | 964 => .movC rHi rRowEnd
            | 965 => .movC rAddr rI
            | 966 => .jump 969
            | 967 => .movC rHi rI
            | 968 => .movC rAddr rRowEnd
            | 969 => .subC rTmp2 rAddr rHi
            | 970 => .addC rMid rN rN
            | 971 => .addC rMid rMid rOne
            | 972 => .subC rTmp rMid rHi
            | 973 => .mulC rMid rHi rTmp
            | 974 => .shrC rMid rMid rOne
            | 975 => .addC rAddr rMid rTmp2
            | 976 => .loadD dCell rAddr
            | 977 => .shrD dCell dCell rE
            | 978 => .jump 979
            | 979 => .cmpEQC rCond rI rRowEnd
            | 980 => .jumpIfC rCond 982
            | 981 => .jump 985
            | 982 => .addD dCell dCell dCell
            | 983 => .shlD dCell dCell rE
            | 984 => .shrD dCell dCell rE
            | 985 => .mulD dX dX dAcc
            | 986 => .subD dCell dCell dX
            | 987 => .mulD dCell dCell dOne
            | 988 => .constD dX 0
            | 989 => .subD dCell dX dCell
            | 990 => .movD dX dCell
            | 991 => .movC rI rW
            | _ => .faultI
  else
    if pc < 1120 then
      if pc < 1056 then
        if pc < 1024 then
          match pc with
            | 992 => .movC rRowEnd rW
            | 993 => .cmpLTC rCond rI rRowEnd
            | 994 => .jumpIfC rCond 998
            | 995 => .movC rHi rRowEnd
            | 996 => .movC rAddr rI
            | 997 => .jump 1000
            | 998 => .movC rHi rI
            | 999 => .movC rAddr rRowEnd
            | 1000 => .subC rTmp2 rAddr rHi
            | 1001 => .addC rMid rN rN
            | 1002 => .addC rMid rMid rOne
            | 1003 => .subC rTmp rMid rHi
            | 1004 => .mulC rMid rHi rTmp
            | 1005 => .shrC rMid rMid rOne
            | 1006 => .addC rAddr rMid rTmp2
            | 1007 => .loadD dCell rAddr
            | 1008 => .shrD dCell dCell rE
            | 1009 => .jump 1010
            | 1010 => .mulD dCell dCell dX
            | 1011 => .movD dOut dCell
            | 1012 => .movC rI rW
            | 1013 => .movC rRowEnd rCursor
            | 1014 => .cmpLTC rCond rI rRowEnd
            | 1015 => .jumpIfC rCond 1019
            | 1016 => .movC rHi rRowEnd
            | 1017 => .movC rAddr rI
            | 1018 => .jump 1021
            | 1019 => .movC rHi rI
            | 1020 => .movC rAddr rRowEnd
            | 1021 => .subC rTmp2 rAddr rHi
            | 1022 => .addC rMid rN rN
            | 1023 => .addC rMid rMid rOne
            | _ => .faultI
        else
          match pc with
            | 1024 => .subC rTmp rMid rHi
            | 1025 => .mulC rMid rHi rTmp
            | 1026 => .shrC rMid rMid rOne
            | 1027 => .addC rAddr rMid rTmp2
            | 1028 => .loadD dCell rAddr
            | 1029 => .shrD dCell dCell rE
            | 1030 => .jump 1031
            | 1031 => .cmpEQC rCond rI rRowEnd
            | 1032 => .jumpIfC rCond 1034
            | 1033 => .jump 1037
            | 1034 => .addD dCell dCell dCell
            | 1035 => .shlD dCell dCell rE
            | 1036 => .shrD dCell dCell rE
            | 1037 => .subD dCell dCell dOut
            | 1038 => .jump 1198
            | 1039 => .constC rOne 1
            | 1040 => .movC rI rW
            | 1041 => .movC rRowEnd rW
            | 1042 => .cmpLTC rCond rI rRowEnd
            | 1043 => .jumpIfC rCond 1047
            | 1044 => .movC rHi rRowEnd
            | 1045 => .movC rAddr rI
            | 1046 => .jump 1049
            | 1047 => .movC rHi rI
            | 1048 => .movC rAddr rRowEnd
            | 1049 => .subC rTmp2 rAddr rHi
            | 1050 => .addC rMid rN rN
            | 1051 => .addC rMid rMid rOne
            | 1052 => .subC rTmp rMid rHi
            | 1053 => .mulC rMid rHi rTmp
            | 1054 => .shrC rMid rMid rOne
            | 1055 => .addC rAddr rMid rTmp2
            | _ => .faultI
      else
        if pc < 1088 then
          match pc with
            | 1056 => .loadD dCell rAddr
            | 1057 => .shrD dCell dCell rE
            | 1058 => .jump 1059
            | 1059 => .movD dX dCell
            | 1060 => .movC rI rCursor
            | 1061 => .movC rRowEnd rCursor
            | 1062 => .cmpLTC rCond rI rRowEnd
            | 1063 => .jumpIfC rCond 1067
            | 1064 => .movC rHi rRowEnd
            | 1065 => .movC rAddr rI
            | 1066 => .jump 1069
            | 1067 => .movC rHi rI
            | 1068 => .movC rAddr rRowEnd
            | 1069 => .subC rTmp2 rAddr rHi
            | 1070 => .addC rMid rN rN
            | 1071 => .addC rMid rMid rOne
            | 1072 => .subC rTmp rMid rHi
            | 1073 => .mulC rMid rHi rTmp
            | 1074 => .shrC rMid rMid rOne
            | 1075 => .addC rAddr rMid rTmp2
            | 1076 => .loadD dCell rAddr
            | 1077 => .shrD dCell dCell rE
            | 1078 => .jump 1079
            | 1079 => .mulD dCell dCell dX
            | 1080 => .movD dX dCell
            | 1081 => .movC rTmp2 rW
            | 1082 => .shrC rW rDiff rOne
            | 1083 => .constC rDiff 5
            | 1084 => .movC rI rTmp2
            | 1085 => .movC rRowEnd rCursor
            | 1086 => .jump 1207
            | 1087 => .subC rDiff rW rOne
            | _ => .faultI
        else
          match pc with
            | 1088 => .mulD dCell dCell dCell
            | 1089 => .subD dCell dCell dX
            | 1090 => .shlD dCell dCell rE
            | 1091 => .shrD dCell dCell rE
            | 1092 => .addC rTmp2 rDiff rDiff
            | 1093 => .shrD dCell dCell rTmp2
            | 1094 => .shlD dCell dCell rDiff
            | 1095 => .movC rTmp2 rI
            | 1096 => .addC rW rDiff rOne
            | 1097 => .constC rDiff 6
            | 1098 => .movD dX dCell
            | 1099 => .movC rRowEnd rCursor
            | 1100 => .jump 1207
            | 1101 => .addC rDiff rW rW
            | 1102 => .movC rW rI
            | 1103 => .addD dOut dCell dX
            | 1104 => .subD dCell dCell dX
            | 1105 => .mulD dX dOut dAcc
            | 1106 => .addC rDiff rDiff rOne
            | 1107 => .jump 1198
            | 1108 => .constC rOne 1
            | 1109 => .movC rI rW
            | 1110 => .movC rRowEnd rW
            | 1111 => .cmpLTC rCond rI rRowEnd
            | 1112 => .jumpIfC rCond 1116
            | 1113 => .movC rHi rRowEnd
            | 1114 => .movC rAddr rI
            | 1115 => .jump 1118
            | 1116 => .movC rHi rI
            | 1117 => .movC rAddr rRowEnd
            | 1118 => .subC rTmp2 rAddr rHi
            | 1119 => .addC rMid rN rN
            | _ => .faultI
    else
      if pc < 1184 then
        if pc < 1152 then
          match pc with
            | 1120 => .addC rMid rMid rOne
            | 1121 => .subC rTmp rMid rHi
            | 1122 => .mulC rMid rHi rTmp
            | 1123 => .shrC rMid rMid rOne
            | 1124 => .addC rAddr rMid rTmp2
            | 1125 => .loadD dCell rAddr
            | 1126 => .shrD dCell dCell rE
            | 1127 => .jump 1128
            | 1128 => .movD dX dCell
            | 1129 => .movC rI rM
            | 1130 => .movC rRowEnd rCursor
            | 1131 => .cmpLTC rCond rI rRowEnd
            | 1132 => .jumpIfC rCond 1136
            | 1133 => .movC rHi rRowEnd
            | 1134 => .movC rAddr rI
            | 1135 => .jump 1138
            | 1136 => .movC rHi rI
            | 1137 => .movC rAddr rRowEnd
            | 1138 => .subC rTmp2 rAddr rHi
            | 1139 => .addC rMid rN rN
            | 1140 => .addC rMid rMid rOne
            | 1141 => .subC rTmp rMid rHi
            | 1142 => .mulC rMid rHi rTmp
            | 1143 => .shrC rMid rMid rOne
            | 1144 => .addC rAddr rMid rTmp2
            | 1145 => .loadD dCell rAddr
            | 1146 => .shrD dCell dCell rE
            | 1147 => .jump 1148
            | 1148 => .mulD dCell dCell dX
            | 1149 => .movD dOut dCell
            | 1150 => .movC rTmp2 rW
            | 1151 => .shrC rW rDiff rOne
            | _ => .faultI
        else
          match pc with
            | 1152 => .constC rDiff 2
            | 1153 => .movC rI rTmp2
            | 1154 => .movC rRowEnd rM
            | 1155 => .jump 1207
            | 1156 => .subC rDiff rW rOne
            | 1157 => .movC rW rI
            | 1158 => .movD dX dCell
            | 1159 => .movC rTmp2 rW
            | 1160 => .addC rW rDiff rOne
            | 1161 => .constC rDiff 3
            | 1162 => .movC rI rTmp2
            | 1163 => .movC rRowEnd rCursor
            | 1164 => .jump 1207
            | 1165 => .subC rDiff rW rOne
            | 1166 => .movC rW rI
            | 1167 => .mulD dCell dCell dX
            | 1168 => .addD dCell dCell dCell
            | 1169 => .shlD dCell dCell rE
            | 1170 => .shrD dCell dCell rE
            | 1171 => .subD dCell dCell dOut
            | 1172 => .cmpEQC rCond rM rCursor
            | 1173 => .jumpIfC rCond 1175
            | 1174 => .jump 1176
            | 1175 => .subD dCell dCell dOut
            | 1176 => .addC rTmp2 rDiff rDiff
            | 1177 => .shrD dCell dCell rTmp2
            | 1178 => .addC rTmp2 rTmp2 rE
            | 1179 => .shlD dCell dCell rTmp2
            | 1180 => .shrD dCell dCell rTmp2
            | 1181 => .shrD dCell dCell rOne
            | 1182 => .mulD dCell dCell dOne
            | 1183 => .shlD dCell dCell rTmp2
            | _ => .faultI
      else
        if pc < 1216 then
          match pc with
            | 1184 => .shrD dCell dCell rTmp2
            | 1185 => .shlD dCell dCell rDiff
            | 1186 => .movD dX dCell
            | 1187 => .addC rW rDiff rOne
            | 1188 => .constC rDiff 4
            | 1189 => .movC rRowEnd rCursor
            | 1190 => .jump 1207
            | 1191 => .addC rDiff rW rW
            | 1192 => .movC rW rI
            | 1193 => .addD dOut dCell dX
            | 1194 => .subD dCell dCell dX
            | 1195 => .mulD dX dOut dAcc
            | 1196 => .constC rOne 1
            | 1197 => .jump 1198
            | 1198 => .shlD dCell dCell rE
            | 1199 => .shrD dCell dCell rE
            | 1200 => .cmpEQC rCond rCursor rLo
            | 1201 => .jumpIfC rCond 1203
            | 1202 => .jump 847
            | 1203 => .constD dOut 1
            | 1204 => .eqD rCond dTmp dOut
            | 1205 => .jumpIfC rCond 872
            | 1206 => .jump 911
            | 1207 => .cmpLTC rCond rI rRowEnd
            | 1208 => .jumpIfC rCond 1212
            | 1209 => .movC rHi rRowEnd
            | 1210 => .movC rAddr rI
            | 1211 => .jump 1214
            | 1212 => .movC rHi rI
            | 1213 => .movC rAddr rRowEnd
            | 1214 => .subC rTmp2 rAddr rHi
            | 1215 => .addC rMid rN rN
            | _ => .faultI
        else
          if pc < 1248 then
            match pc with
              | 1216 => .addC rMid rMid rOne
              | 1217 => .subC rTmp rMid rHi
              | 1218 => .mulC rMid rHi rTmp
              | 1219 => .shrC rMid rMid rOne
              | 1220 => .addC rAddr rMid rTmp2
              | 1221 => .loadD dCell rAddr
              | 1222 => .shrD dCell dCell rE
              | 1223 => .jump 1224
              | 1224 => .cmpEQC rCond rI rRowEnd
              | 1225 => .jumpIfC rCond 1244
              | 1226 => .constC rTmp2 5
              | 1227 => .cmpEQC rCond rDiff rTmp2
              | 1228 => .jumpIfC rCond 1237
              | 1229 => .constC rTmp2 6
              | 1230 => .cmpEQC rCond rDiff rTmp2
              | 1231 => .jumpIfC rCond 1237
              | 1232 => .constC rTmp2 1
              | 1233 => .cmpEQC rCond rDiff rTmp2
              | 1234 => .jumpIfC rCond 1241
              | 1235 => .shrD dCell dCell rOne
              | 1236 => .jump 1244
              | 1237 => .cmpEQC rCond rW rOne
              | 1238 => .jumpIfC rCond 1243
              | 1239 => .shrD dCell dCell rOne
              | 1240 => .jump 1244
              | 1241 => .cmpLTC rCond rOne rM
              | 1242 => .jumpIfC rCond 1235
              | 1243 => .constD dCell 0
              | 1244 => .jump 1245
              | 1245 => .constC rTmp2 1
              | 1246 => .cmpEQC rCond rDiff rTmp2
              | 1247 => .jumpIfC rCond 932
              | _ => .faultI
          else
            match pc with
              | 1248 => .constC rTmp2 2
              | 1249 => .cmpEQC rCond rDiff rTmp2
              | 1250 => .jumpIfC rCond 1156
              | 1251 => .constC rTmp2 3
              | 1252 => .cmpEQC rCond rDiff rTmp2
              | 1253 => .jumpIfC rCond 1165
              | 1254 => .constC rTmp2 4
              | 1255 => .cmpEQC rCond rDiff rTmp2
              | 1256 => .jumpIfC rCond 1191
              | 1257 => .constC rTmp2 5
              | 1258 => .cmpEQC rCond rDiff rTmp2
              | 1259 => .jumpIfC rCond 1087
              | 1260 => .jump 1101
              | _ => .faultI

/-- Final fetch: linked program below 760, except 496 jumps to the
checker and 498 is the charged reject halt; checker, emitter and evaluator instructions at ≥ 760. -/
def solverInstrAt (pc : ℕ) : Instr :=
  if pc = 496 then .jump pcCheckerEntry
  else if pc = 498 then .haltZ
  else if 760 ≤ pc then ramBodyEF pc
  else linkedInstrAt2 pc

theorem solverInstrAt_496 : solverInstrAt 496 = .jump pcCheckerEntry := rfl

theorem solverInstrAt_498 : solverInstrAt 498 = .haltZ := rfl

@[simp] theorem solverInstrAt_901 : solverInstrAt 901 = .constD dTmp 0 := rfl
@[simp] theorem solverInstrAt_902 : solverInstrAt 902 = .eqD rCond dZero dTmp := rfl
@[simp] theorem solverInstrAt_903 : solverInstrAt 903 = .jumpIfC rCond 498 := rfl
@[simp] theorem solverInstrAt_904 : solverInstrAt 904 = .constC rLo 0 := rfl
@[simp] theorem solverInstrAt_905 : solverInstrAt 905 = .cmpLTC rCond rLo rN := rfl
@[simp] theorem solverInstrAt_906 : solverInstrAt 906 = .jumpIfC rCond 908 := rfl
@[simp] theorem solverInstrAt_907 : solverInstrAt 907 = .haltZ := rfl
@[simp] theorem solverInstrAt_908 : solverInstrAt 908 = .constD dTmp 0 := rfl
@[simp] theorem solverInstrAt_909 : solverInstrAt 909 = .movC rCursor rLo := rfl
@[simp] theorem solverInstrAt_910 : solverInstrAt 910 = .jump pcEvalEntry := rfl
@[simp] theorem solverInstrAt_911 : solverInstrAt 911 = .shlD dX dX rE := rfl
@[simp] theorem solverInstrAt_912 : solverInstrAt 912 = .addC rAddr rLo rLo := rfl
@[simp] theorem solverInstrAt_913 : solverInstrAt 913 = .storeD rAddr dX := rfl
@[simp] theorem solverInstrAt_914 : solverInstrAt 914 = .addC rAddr rAddr rOne := rfl
@[simp] theorem solverInstrAt_915 : solverInstrAt 915 = .storeD rAddr dCell := rfl
@[simp] theorem solverInstrAt_916 : solverInstrAt 916 = .addC rLo rLo rOne := rfl
@[simp] theorem solverInstrAt_917 : solverInstrAt 917 = .jump 905 := rfl

theorem solverInstrAt_of_ne {pc : ℕ} (h496 : pc ≠ 496) (h498 : pc ≠ 498)
    (h760 : pc < 760) : solverInstrAt pc = linkedInstrAt2 pc := by
  unfold solverInstrAt
  rw [ite_eq_right h496, ite_eq_right h498, ite_eq_right (by omega : ¬ 760 ≤ pc)]

set_option maxRecDepth 4096 in
/-- Every jump target of the final program (below `progLenSolver`) is
itself below `progLenSolver`: a decidable check over the finite program. -/
theorem solverInstrAt_jumpTarget_lt :
    ∀ pc, pc < progLenSolver →
      (match solverInstrAt pc with
      | .jump t => t
      | .jumpIfC _ t => t
      | _ => 0) < progLenSolver := by
  decide

set_option maxRecDepth 4096 in
/-- One solver step from a label below `progLenSolver` stays below it. -/
theorem solverInstrAt_step_pc_lt {n w : ℕ} {s : RamState n w}
    (hrun : s.st = RamStatus.running) (hpc : s.pc < progLenSolver) :
    (stepAt solverInstrAt s).pc < progLenSolver := by
  have hpc1259 : s.pc < 1261 := hpc
  show (stepAt solverInstrAt s).pc < 1261
  rcases (stepAt_pc_cases (prog := solverInstrAt) hrun) with
    h | h | ⟨t, hh, ht⟩ | ⟨c, t, hh, ht⟩
  · by_cases hlast : s.pc = 1260
    · have hfetch : solverInstrAt s.pc = .jump 1101 := by
        rw [hlast]
        rfl
      have e := stepAt_jump hrun hfetch
      have epc0 := congrArg RamState.pc e
      rw [h] at epc0
      have epc : s.pc + 1 = 1101 := epc0
      omega
    · rw [h]
      omega
  · rw [h]; exact hpc1259
  · rw [ht]
    have h2 := solverInstrAt_jumpTarget_lt s.pc hpc
    rw [hh] at h2
    exact h2
  · rw [ht]
    have h2 := solverInstrAt_jumpTarget_lt s.pc hpc
    rw [hh] at h2
    exact h2

/-- Solver executions starting below `progLenSolver` never leave it. -/
theorem solverInstrAt_run_pc_lt {n w : ℕ} :
    ∀ (t : ℕ) (s : RamState n w), s.pc < progLenSolver →
      (runStepsAt solverInstrAt t s).pc < progLenSolver := by
  intro t
  induction t with
  | zero => intro s hs; exact hs
  | succ t ih =>
      intro s hs
      rw [runStepsAt_succ]
      by_cases hrun : s.st = RamStatus.running
      · exact ih (stepAt solverInstrAt s) (solverInstrAt_step_pc_lt hrun hs)
      · rw [stepAt_of_not_running hrun]
        exact ih s hs

end Dyadic.RankOne
